"""Certify the geometric inputs and check a complete saved forest.

Python standard library plus the compiled integer checker replay.rs.
No invocation of the C++ search, FLINT, or any saved statistics.
"""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor, as_completed
from math import comb
import os
from pathlib import Path
import subprocess
import time

from rational import run
from mesh import DATA


def replay_all(checker, folder, jobs, parts, log):
    checker = Path(checker).resolve(strict=True)
    folder = Path(folder).resolve(strict=True)
    expected = comb(28, 21)
    if not 1 <= jobs <= parts <= expected:
        raise ValueError("Require 1 <= jobs <= parts <= binomial(28,21)")
    files = [folder / ("tree-%06d.bin" % r) for r in range(parts)]
    if any(not t.is_file() or not t.stat().st_size for t in files):
        raise ValueError("Missing or empty proof file")
    run(DATA / "seed.csv")

    def recheck(r):
        cmd = [str(checker), str(DATA/"cover.txt"), str(r), str(parts), str(files[r])]
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0
        reply = subprocess.run(cmd, creationflags=flags, stdout=subprocess.PIPE,
                               text=True, check=True).stdout.split()
        if len(reply) != 9 or reply[0] != "REPLAY":
            raise ValueError("Invalid replay response")
        row = list(map(int, reply[1:]))
        if row[:3] != [r, parts, len(range(r, expected, parts))]:
            raise ValueError("Wrong placement count or residue: "+repr(row))
        return row

    def process(f):
        t0 = time.monotonic()
        if f:
            writer = csv.writer(f)
            writer.writerow(["residue", "modulus", "placements", "entered",
                             "nodes", "dual", "local", "depth"])
        rows = {}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            tasks = {pool.submit(recheck,r):r for r in range(parts)}
            try:
                for task in as_completed(tasks):
                    r = tasks[task]
                    row = task.result()
                    if row[0] != r or r in rows:
                        raise ValueError("Repeated or incorrect residue")
                    rows[r] = row
                    if f:
                        writer.writerow(row)
                        f.flush()
                    if len(rows)%max(1,parts//32) == 0 or len(rows) == parts:
                        print("  Replayed %d/%d parts; %.1f s" %
                              (len(rows), parts, time.monotonic()-t0), flush=True)
            except BaseException:
                for task in tasks:
                    task.cancel()
                raise
        if set(rows) != set(range(parts)):
            raise RuntimeError("Missing residue")
        sums = [sum(row[j] for row in rows.values()) for j in range(2,7)]
        if sums[0] != expected or sums[4] < 1:
            raise RuntimeError("Incomplete forest")
        print("Placements: %d; entered: %d; refinement nodes: %d; "
              "integer dual exclusions: %d; local leaves: %d" % tuple(sums))
        print("Greatest depth:",max(r[7] for r in rows.values()))
        print("PASS: integer-only replay of all %d placements." % expected, flush=True)

    if log:
        with log.open("x", encoding="ascii", newline="") as f:
            process(f)
    else:
        process(None)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checker", type=Path)
    ap.add_argument("folder", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--parts", type=int, default=503)
    ap.add_argument("--log", type=Path)
    args = ap.parse_args()
    replay_all(args.checker, args.folder, args.jobs, args.parts, args.log)
