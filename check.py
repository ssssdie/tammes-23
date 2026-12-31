"""Run the Tammes-23 certificates. Default: algebra, rational geometry, full search and Rust replay."""
import argparse
from math import comb
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
SRC = BASE/"certificate"
BUILD = BASE/"build"
SUFFIX = ".exe" if os.name == "nt" else ""


def tool(rust, supplied):
    if supplied:
        return supplied.resolve(strict=True)
    src = SRC / ("replay.rs" if rust else "cover_search.cpp")
    target = BUILD / (src.stem + SUFFIX)
    if (target.is_file() and target.stat().st_size > 0
            and target.stat().st_mtime_ns >= src.stat().st_mtime_ns):
        return target
    BUILD.mkdir(exist_ok=True)
    if rust:
        cc = shutil.which("rustc")
        opts = ["--edition=2021", "-O", "-C", "overflow-checks=yes"]
        if cc and os.name == "nt":
            # The bundled MinGW linker can fail on a non-ASCII sysroot.
            root = subprocess.check_output([cc, "--print", "sysroot"], cwd=BASE,
                                           encoding="utf-8").strip()
            if not root.isascii() and Path(root).drive.lower() == BASE.drive.lower():
                relative = os.path.relpath(root, BASE)
                if relative.isascii():
                    opts += ["--sysroot", relative]
    else:
        cc = shutil.which("g++") or shutil.which("clang++")
        opts = ["-std=c++20", "-O3"]
        if not cc:
            cc = shutil.which("zig")
            opts.insert(0, "c++")
    if not cc:
        raise SystemExit("Missing %s; see REPRODUCE.md for build instructions." %
                         ("rustc" if rust else "g++, clang++ or zig"))
    print("Building", src.name, flush=True)
    # A failed link must not leave a newer, unusable executable in the cache.
    with TemporaryDirectory(dir=BUILD) as tmp:
        built = Path(tmp) / target.name
        subprocess.run([cc, *opts, src.relative_to(BASE), "-o", built.relative_to(BASE)],
                       cwd=BASE, check=True)
        if not built.stat().st_size:
            raise SystemExit("Empty compiler output for "+src.name)
        built.replace(target)
    return target


def python(script, *args):
    subprocess.run([sys.executable, "-B", SRC/script, *args], check=True)


def nearby():
    for script in ("strata.py", "irreducible.py", "witness.py", "extremal.py", "reach.py",
                   "cooperation.py"):
        python(script)


def one_rank(rank, producer, checker):
    """Set the stream stride to the number of placements: one root, never a full run."""
    size = comb(28, 21)
    with TemporaryDirectory(prefix="tammes-rank-") as tmp:
        tree = Path(tmp)/"tree.bin"
        args = [SRC/"data"/"cover.txt", str(rank), str(size), tree]
        print("Generating one placement:", rank, flush=True)
        generated = subprocess.check_output([producer, *args], text=True).splitlines()
        if len(generated) != 2 or generated[1] != "Worker complete. All residue classes are required.":
            raise SystemExit("Incomplete single-placement response from producer.")
        stats = generated[0].split()
        if len(stats) != 9 or stats[:4] != ["COVER", str(rank), str(size), "1"]:
            raise SystemExit("Incorrect placement or count from producer.")
        print("Replaying", tree.stat().st_size, "bytes with the integer checker.", flush=True)
        checked = subprocess.check_output([checker, *args], text=True).split()
        if checked != ["REPLAY", *stats[1:]]:
            raise SystemExit("Single-placement replay disagrees with production.")
        print("Nonzero instructions: %s; dual leaves: %s; template leaves: %s; depth: %s."
              % tuple(checked[5:]))
    print("PASS: rank %d only. This is not a global proof." % rank)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions before running the checks.")
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="short input checks, no global search")
    mode.add_argument("--rank", type=int, metavar="R",
                      help="generate and check only rank R (0 to 1184039); diagnostic, not global")
    mode.add_argument("--smoke", action="store_true", help="short positive and negative tree tests only")
    mode.add_argument("--generate", metavar="NEW_DIR", type=Path,
                      help="produce and save a full forest, without replaying it")
    mode.add_argument("--read", metavar="DIR", type=Path,
                      help="check a saved forest; no FLINT or C++ required")
    mode.add_argument("--keep", metavar="NEW_DIR", type=Path,
                      help="save the forest during a full search and replay")
    p.add_argument("--packing", action="store_true",
                   help="only the equal-ball theorem: standard-library geometry and integer trees")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--parts", type=int, default=503,
                   help="number of files; must agree with the producer for --read")
    p.add_argument("--log", type=Path, help="new CSV of per-file statistics")
    p.add_argument("--producer", type=Path, help="explicit executable built from cover_search.cpp")
    p.add_argument("--checker", type=Path, help="explicit executable built from replay.rs")
    p.add_argument("--no-pause", action="store_true", help=argparse.SUPPRESS)
    args = p.parse_args()
    if args.rank is not None and not 0 <= args.rank < comb(28, 21):
        p.error("--rank must be between 0 and 1184039 inclusive.")
    if args.log and (args.quick or args.smoke or args.rank is not None):
        p.error("The short checks do not generate coverage statistics.")
    common = ["--jobs", str(args.jobs), "--parts", str(args.parts)]
    if args.log:
        common += ["--log", args.log]
    if args.read:
        if not args.packing:
            nearby()
        python("replay_all.py", tool(True, args.checker), args.read, *common)
        return

    python("rational.py")
    if args.rank is not None:
        one_rank(args.rank, tool(False, args.producer), tool(True, args.checker))
        return
    if not args.smoke and not args.packing:
        nearby()
    if args.quick:
        python("degrees.py")
        if not args.packing:
            python("verify.py")
        return
    producer = tool(False, args.producer)
    if args.smoke:
        python("smoke.py", producer, tool(True, args.checker))
        return
    options = list(common)
    if args.generate or args.keep:
        options += ["--save", args.generate or args.keep]
    if not args.generate:
        options += ["--replay", tool(True, args.checker)]
    if args.packing:
        python("parallel.py", producer, SRC/"data"/"cover.txt", *options)
    else:
        python("verify.py", "--search", producer, *options)


if __name__ == "__main__":
    try:
        main()
    except (subprocess.CalledProcessError, OSError) as err:
        sys.exit("Verification did not finish: "+str(err))
