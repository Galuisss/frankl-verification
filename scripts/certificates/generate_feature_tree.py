"""Encode each laminar record's immediate children and uncovered atomic pieces."""
from pathlib import Path
import struct

out = Path(__file__).resolve().parents[2] / "Frankl" / "CertificateRanks"
records = list(struct.iter_unpack("<24I", (out / "CoarseBoxes.bin").read_bytes()))
atoms = list(struct.iter_unpack("<3I", (out / "FeatureAtoms.bin").read_bytes()))
children = [[] for _ in records]
stack = []
for i in sorted(range(len(records)), key=lambda i: (records[i][22], -records[i][23])):
    left, right = records[i][-2:]
    while stack and records[stack[-1]][23] <= left:
        stack.pop()
    if stack:
        children[stack[-1]].append((left, right, 2*i+1))
    stack.append(i)
for i, (left, right, owner) in enumerate(atoms):
    children[owner].append((left, right, 2*i))

with (out / "FeatureTree.bin").open("wb") as stream:
    for pieces in children:
        codes = [c+1 for _, _, c in sorted(pieces)]
        stream.write(struct.pack("<4H", *(codes+[0]*(4-len(codes)))))


root = out.parents[1]
cells = root / "Frankl" / "FeatureTreeCells"
cells.mkdir(exist_ok=True)
parts = []
for block_lo in range(0, len(records), 4096):
    block_hi = min(block_lo+4096, len(records))
    name = f"Region{block_lo//4096:02d}"
    parts.append(name)
    lines = ["import Frankl.FeatureTreeData", "", "set_option maxRecDepth 100000",
             "set_option maxHeartbeats 0", "namespace Frankl.CertificateFeature", ""]
    proofs = []
    for lo in range(block_lo, block_hi, 512):
        hi = min(lo+512, block_hi)
        lines += [f"private theorem part{lo} : CoversIndices TreeLocal {lo} {hi} :=",
                  f"  coversIndices_of_fin {lo} {hi-lo} (by decide +kernel)", ""]
        proofs.append(f"part{lo}")
    result = proofs[-1]
    for proof in reversed(proofs[:-1]):
        result = f"(coversIndices_join {proof} {result})"
    lines += [f"theorem verified{name} : CoversIndices TreeLocal {block_lo} {block_hi} :=",
              f"  {result}", "", "end Frankl.CertificateFeature"]
    (cells / f"{name}.lean").write_text("\n".join(lines)+"\n")
imports = [f"import Frankl.FeatureTreeCells.{name}" for name in parts]
result = f"verified{parts[-1]}"
for name in reversed(parts[:-1]):
    result = f"(coversIndices_join verified{name} {result})"
lines = imports + ["", "namespace Frankl.CertificateFeature", "",
    "theorem all_tree_nodes (i : Fin 26161) : TreeLocal i.val := by",
    f"  have H : CoversIndices TreeLocal 0 26161 := {result}",
    "  exact H i.val (Nat.zero_le _) i.isLt", "", "end Frankl.CertificateFeature"]
(root / "Frankl" / "FeatureTreeCells.lean").write_text("\n".join(lines)+"\n")
