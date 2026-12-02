"""Reconstruct the manuscript planes, check the capped proposals, and pack the covers.

Run with OPENBLAS_NUM_THREADS=1 and python-flint, NumPy, and SciPy installed.
"""
from verify_manuscript import main as reconstruct
from patch_mean_cap import apply_patches
from compress_rank_boxes import main as compress
from generate_packed_ranks import main as pack
from generate_coefficient_proofs import main as coefficients
from generate_membership_proofs import main as memberships
from generate_feature_atoms import main as atoms
from pathlib import Path
import subprocess
import sys

if __name__=='__main__':
    reconstruct()
    apply_patches()
    compress()
    pack()
    coefficients()
    memberships()
    atoms()
    subprocess.run([sys.executable, str(Path(__file__).with_name("generate_feature_tree.py"))], check=True)
