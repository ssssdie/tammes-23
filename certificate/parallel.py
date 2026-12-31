"""Distribute the exhaustive proof, checking that every root occurs once."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from math import comb
from pathlib import Path
import argparse
import csv
import os
import subprocess
from tempfile import TemporaryDirectory
import time

TOTAL = comb(28, 21)
HEADER = ('residue', 'modulus', 'placements', 'entered', 'nodes', 'dual', 'local', 'depth')


def launch(exe, data, jobs, parts, log=None, replay=None, save=None):
    if not 1 <= jobs <= parts <= TOTAL:
        raise ValueError("Require 1 <= jobs <= parts <= %d" % TOTAL)
    exe, data = Path(exe).resolve(), Path(data).resolve()
    if not exe.is_file() or not data.is_file():
        raise FileNotFoundError("Expected compiled executable and certified input")
    if replay is not None:
        replay = Path(replay).resolve()
        if not replay.is_file():
            raise FileNotFoundError("Expected compiled replay executable")
    if save is not None:
        save = Path(save).resolve()
        save.mkdir()
    start = time.monotonic()

    def worker(i):
        if replay is not None and save is None:
            with TemporaryDirectory(prefix="tammes-") as tmp:
                return generate(i, Path(tmp)/"tree.bin")
        path = None if save is None else save/("tree-%06d.bin" % i)
        return generate(i, path)

    def generate(i, path):
        cmd = [str(exe), str(data), str(i), str(parts)]
        if path is not None:
            cmd.append(str(path))
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == 'nt' else 0
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, text=True, creationflags=flags)
        if proc.returncode != 0:
            raise RuntimeError("Search failed on residue %d of %d" % (i,parts))
        lines = proc.stdout.splitlines()
        done = ("Worker complete. All residue classes are required." if parts > 1
                else "PASS: all placements resolved.")
        if len(lines) != 2 or not lines[0].startswith("COVER ") or lines[1] != done:
            raise RuntimeError("Unexpected worker response: "+repr(proc.stdout))
        row = list(map(int,lines[0].split()[1:]))
        if (len(row) != len(HEADER) or row[:3] != [i, parts, 1+(TOTAL-1-i)//parts]
                or min(row) < 0 or row[2] < row[3] or row[4] < row[3]
                or row[4] < row[5]+row[6] or row[7] > 400):
            raise RuntimeError("Invalid coverage record: "+repr(row))
        if replay is not None:
            check = [str(replay), str(data), str(i), str(parts), str(path)]
            result = subprocess.run(check, text=True, stdout=subprocess.PIPE,
                                    creationflags=flags, check=True)
            if result.stdout.split() != ["REPLAY"]+list(map(str, row)):
                raise RuntimeError("Replay disagrees for residue %d" % i)
        return row

    def record(f):
        out = csv.writer(f) if f else None
        if out:
            out.writerow(HEADER)
            f.flush()
        rows = {}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            pending = [pool.submit(worker,i) for i in range(parts)]
            try:
                for item in as_completed(pending):
                    row = item.result()
                    if row[0] in rows:
                        raise RuntimeError("Duplicate residue")
                    rows[row[0]] = row
                    if out:
                        out.writerow(row)
                        f.flush()
                    if len(rows)%max(1,parts//32) == 0 or len(rows) == parts:
                        nodes = sum(r[4] for r in rows.values())
                        print("  %d/%d parts; %d nodes; %.1f s" % (
                            len(rows), parts, nodes, time.monotonic()-start), flush=True)
            except BaseException:
                for item in pending:
                    item.cancel()
                raise
        if set(rows) != set(range(parts)):
            raise RuntimeError("Missing residue")
        totals = [sum(r[j] for r in rows.values()) for j in range(2,7)]
        if totals[0] != TOTAL or totals[-1] == 0:
            raise RuntimeError("Incomplete cover")
        print("Placements: %d; entered: %d; refinement nodes: %d; "
              "integer dual exclusions: %d; local leaves: %d" % tuple(totals))
        print("Greatest depth:",max(r[7] for r in rows.values()))
        if replay is not None:
            print("PASS: all trees replayed with the integer-only verifier.")
        print("PASS: exhaustive cover; all %d placements resolved." % TOTAL,flush=True)

    if log is None:
        record(None)
    else:
        with Path(log).open('x', encoding='ascii', newline='') as f:
            record(f)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe",type=Path)
    parser.add_argument("data",type=Path)
    parser.add_argument("--jobs",type=int,default=4)
    parser.add_argument("--parts",type=int,default=503)
    parser.add_argument("--log",type=Path)
    parser.add_argument("--replay",type=Path,help="check generated trees using this executable")
    parser.add_argument("--save",type=Path,help="new directory for all generated trees")
    args = parser.parse_args()
    launch(args.exe,args.data,args.jobs,args.parts,args.log,args.replay,args.save)
