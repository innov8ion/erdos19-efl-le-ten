#!/usr/bin/env python3
"""Concatenate Core, Data and Main into the single file the isitsolved.com checker takes."""
import re
def body(path):
    s = open(path).read()
    s = re.sub(r"^import .*\n", "", s, flags=re.M)
    return s.strip() + "\n"
main = body("Erdos19Lt10/Main.lean")
main = main.replace("example : @solution = @Erdos19.erdos_19.variants.lt_ten := rfl\n\n", "")
main = main.replace("\n#print axioms Erdos19.solution\n", "\n")
out = ("import FormalConjectures.ErdosProblems.«19»\nimport Mathlib\n\n"
       + body("Erdos19Lt10/Core.lean") + "\n" + body("Erdos19Lt10/Data.lean") + "\n" + main)
# keep only the first module docstring; later ones become plain comments
first = out.index("/-!")
out = out[:first + 3] + out[first + 3:].replace("/-!", "/-")
open("Solution.lean", "w").write(out)
