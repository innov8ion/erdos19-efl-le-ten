#!/usr/bin/env python3
"""Emit Lean data and check theorems from gen/data.json.  usage: emit.py data.json lo hi chunk"""
import json, sys
d = json.load(open(sys.argv[1]))
lo, hi, chunk = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
def wrap(items, indent="  ", width=98):
    lines, cur = [], indent
    for k, it in enumerate(items):
        tok = it + ("," if k + 1 < len(items) else "")
        if len(cur) + len(tok) + 1 > width and cur.strip():
            lines.append(cur.rstrip()); cur = indent
        cur += tok + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)
def lst(r): return "[" + ", ".join(map(str, r)) + "]"
for n in range(lo, hi + 1):
    D = d[str(n)]
    R, H, C = D["R"], D["H"], D["C"]
    print(f"/-- Representatives of the linear families of lines with at least three points on "
          f"{n} points. -/")
    print(f"def R{n} : List (List ℕ) := [\n" + wrap([lst(r) for r in R]) + "]\n")
    names = []
    for k in range(0, len(R), chunk):
        nm = f"D{n}_{k // chunk}"; names.append(nm)
        rows = [f"({lst(R[i])}, {H[i]}, {C[i]})" for i in range(k, min(k + chunk, len(R)))]
        print(f"/-- Rows `(family, relabelling hints, colouring certificate)` for `R{n}`. -/")
        print(f"def {nm} : List (List ℕ × ℕ × ℕ) := [\n" + wrap(rows) + "]\n")
        print(f"theorem chk{n}_{k // chunk} : {nm}.all (rowF {n} R{n}) = true := by decide +kernel\n")
    cat = " ++ ".join(names)
    chks = ", ".join(f"chk{n}_{k}" for k in range(len(names)))
    print(f"/-- Every linear family of lines with at least two points on {n} points has a proper "
          f"{n}-colouring. -/")
    print(f"theorem col{n} (E : Finset (Line {n})) (hE : Lin E) (hE2 : ∀ a ∈ E, 2 ≤ a.card) : Col E :=")
    print(f"  col_of_rows {n} (by norm_num) R{n} ({cat}) (by decide +kernel) (by decide +kernel)")
    if len(names) == 1:
        print(f"    chk{n}_0 E hE hE2\n")
    else:
        print(f"    (by simp only [List.all_append, {chks}, Bool.and_self]) E hE hE2\n")
