"""Run via 'lake env python .../check_lemmas.py' in a mathlib v4.24.0 checkout."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
from mesh_input import check as check_mesh
from star_input import check as check_stars
from realization_input import check as check_example
from dual_input import check as check_dual
from template_input import check as check_templates

MESH = ("Winding","Chains","GridRim","GridChecker","MeshData","MeshProof","Roots","Marks","Targets")
STARS = ("StarData","StarRules","StarProof","StarOrder","StarSlide","StarJoin")
EXAMPLE = ("ExampleData","ExampleBox","ExampleRows","ExampleProof",
           "DualData","DualBound","DualRows","DualMatrix","DualAction","DualResidual","DualProof",
           "Frames","Alignment","Component","TemplateData","TemplateRows","TemplateMap",
           "TemplateHit","Reduction","RigidLevel","TurnMotion","ContactCut","ContactWalk",
           "ContactBend","Hinge","Flex","AnchorFrame","MarkedFrame","Representative")
TREE = ("Plane","Retain","PairBound","Carriers","Unary","BoxRows","Farkas",
        "Matching","Derivation","Forest","Polygon","Crossings","LeafRows","ReplayStack")
CHAMBER = ("Bands","SupportCover","CutData","CapCut","RayMap","Triangle",
           "CoreWalks","GraphTypes","Picture","Catalogue","Balls","Orthogonal",
           "ProductSpace","PlaneTurn","Orientation","Components","Count","Collar",
           "LabelRecovery","Persistence","ProperFrames","Islands",
           "Clearance","Restoration","ReturnPath","ChordBounds","InnerArc","CapNormal",
           "FrameChange","Nearest","ChordPair","Projection","Deformation","Sublevels")
SOURCES = ("Chart", "Interpolation", "Exclusion", "Trimming", "Rounding",
           "Barrier", "Stress", "Growth", "Normal", "Slacks", "Repair") + MESH + STARS + EXAMPLE + TREE + CHAMBER
HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def check():
    check_mesh()
    check_stars()
    check_example()
    check_dual()
    check_templates()
    version = subprocess.check_output(["lean","--version"],text=True)
    print(version.strip(),flush=True)
    if "version 4.24.0," not in version:
        raise SystemExit("Use Lean 4.24.0 and mathlib v4.24.0.")
    # Resolve the search path before changing to the temporary build directory.
    libs = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    with TemporaryDirectory(prefix="tammes-lean-") as tmp:
        env = dict(os.environ,LEAN_PATH=os.pathsep.join([tmp,*libs]))
        names = []
        for module in SOURCES:
            print("Checking",module,flush=True)
            src = (HERE/(module+".lean")).read_text(encoding="utf-8")
            Path(tmp,module+".lean").write_text(src,encoding="utf-8")
            prefix = "Tammes23." + ("Grid." if module=="Rounding" else
                                    "Mesh." if module in MESH else
                                    "Stars." if module in STARS else
                                    "Example." if module in EXAMPLE else
                                    "Tree." if module in TREE else
                                    "Chamber." if module in CHAMBER else "")
            # Exclude documentation lines such as "theorem takes arbitrary ...".
            code = re.sub(r"/-.*?-/", "", src, flags=re.S)
            names.extend(prefix+name for name in re.findall(r"(?m)^theorem ([^ \n]+)",code))
            subprocess.run(["lean","-DwarningAsError=true","-o",module+".olean",module+".lean"],
                           cwd=tmp,env=env,check=True)
        audit = "".join("import "+m+"\n" for m in SOURCES)
        audit += "".join("#print axioms "+n+"\n" for n in names)
        Path(tmp,"Audit.lean").write_text(audit,encoding="utf-8")
        result = subprocess.run(["lean","-DwarningAsError=true","Audit.lean"],
                                cwd=tmp,env=env,stdout=subprocess.PIPE,encoding="utf-8")
        if result.returncode:
            raise SystemExit("Axiom audit failed:\n"+result.stdout)
        # A declaration may depend on fewer than the three standard axioms.
        message = result.stdout
        count = message.count("depends on axioms:")+message.count("does not depend on any axioms")
        if count != len(names) or not names:
            raise SystemExit("Unexpected axiom report:\n"+message)
        used = {a.strip() for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]",message)
                for a in group.split(",") if a.strip()}
        if used-ALLOWED or not used or "sorryAx" in message:
            raise SystemExit("Unexpected axiom report:\n"+message)
        print("PASS:",len(names),"theorems; reported axioms:",", ".join(sorted(used)))


if __name__ == "__main__":
    check()
