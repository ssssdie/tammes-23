"""Positive and negative tests of the binary proof stream, not a global check."""
from math import comb
from pathlib import Path
import argparse
import subprocess
from tempfile import TemporaryDirectory

from mesh import DATA

RANK = 294920
TOTAL = comb(28, 21)


def test(producer, checker):
    valid = bytes.fromhex((DATA/"sample.hex").read_text(encoding="ascii"))
    if valid[450:452] != bytes([44,16]) or len(valid) != 1891:
        raise ValueError("Expected the supplied one-root test case")
    with TemporaryDirectory(prefix="tammes-test-") as tmp:
        tree = Path(tmp)/"test.bin"
        args = [DATA/"cover.txt",str(RANK),str(TOTAL),tree]

        def replay():
            return subprocess.run([checker,*args], capture_output=True, text=True)

        def accept(expected):
            r = replay()
            if r.returncode or r.stdout.split() != ["REPLAY",*expected]:
                raise RuntimeError("Valid tree failed: "+r.stdout+r.stderr)

        def reject(reason, contents):
            tree.write_bytes(contents)
            if replay().returncode == 0:
                raise RuntimeError("Invalid certificate accepted: "+reason)
            print("  rejected:", reason)

        s = subprocess.run([producer,*args], check=True, text=True, capture_output=True)
        line = s.stdout.splitlines()[0].split()
        if line[:5] != ["COVER",str(RANK),str(TOTAL),"1","1"]:
            raise RuntimeError("Unexpected producer output: "+s.stdout)
        accept(line[1:])
        tree.write_bytes(valid)
        accept([str(RANK),str(TOTAL),"1","1","748","2","0","20"])
        print("  accepted: regenerated tree and supplied example")

        reject("incorrect root", (RANK+1).to_bytes(4,"little")+valid[4:])
        reject("false elimination", valid[:4]+bytes([0]))
        reject("false localization", valid[:4]+bytes([43]))
        reject("unknown instruction", valid[:4]+bytes([45]))
        reject("empty dual", valid[:451]+bytes([0])+valid[452:])
        reject("invalid row", valid[:452]+bytes([255,255])+valid[454:])
        reject("oversized weight", valid[:454]+(2**40+1).to_bytes(6,"little")+valid[460:])
        zeros = bytearray(valid)
        for j in range(16):
            zeros[454+8*j:460+8*j] = bytes(6)
        reject("zeroed dual", zeros)
        reject("missing last action", valid[:-1])
        reject("extra byte", valid+b"\0")
    print("PASS: stream tests for ONE placement only. Full cover not run.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("producer",type=Path)
    p.add_argument("checker",type=Path)
    a = p.parse_args()
    test(a.producer.resolve(strict=True),a.checker.resolve(strict=True))
