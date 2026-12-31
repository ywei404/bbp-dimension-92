"""Prefer the full preprint if one accompanies this code snapshot."""
from pathlib import Path
PAPER = ("BBP_Dimension_92.tex" if Path(__file__).with_name("BBP_Dimension_92.tex").is_file()
         else "verification_input.tex")
