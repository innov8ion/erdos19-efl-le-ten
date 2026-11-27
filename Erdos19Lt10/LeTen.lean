import Erdos19Lt10.Main
import Erdos19Lt10.Data10.Col

/-!
# Erdős Problem 19 for `n ≤ 10`

Hindman's 1981 paper (Canad. J. Math. 33, 563–570, p. 569) reports a computer verification that
covers every configuration whose cliques of size at least three span at most ten points, and so in
particular `n ≤ 10` (as Kirchweger, Peitl and Szeider, SAT 2023, also describe it). Romero and
Alonso-Pecina (2014) extended the verification to `n ≤ 12`. formal-conjectures states only the case
`n < 10` (`Erdos19.erdos_19.variants.lt_ten`). The proof below checks `n = 10` directly.

The case `n = 10` follows from the same kernel-checked classification as `n < 10`: the 5250
linear families of lines with at least three points on ten points (`Erdos19.Core.R10`), each
with a proper 10-colouring of the family completed by pairs.
-/

namespace Erdos19

open EFLConfig

/-- The Erdős–Faber–Lovász conjecture holds for `n ≤ 10`. -/
theorem erdos_19_le_ten :
    ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n ≤ 10 → C.graph.chromaticNumber = n := by
  intro V n C hn
  rcases Nat.lt_or_eq_of_le hn with h | rfl
  · exact solution V n C h
  · refine le_antisymm ?_ C.le_chromaticNumber
    apply SimpleGraph.Colorable.chromaticNumber_le
    exact colorable_of_col C Core.col10

/-- The `n < 10` statement of formal-conjectures is the special case. -/
example : ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n < 10 → C.graph.chromaticNumber = n :=
  fun V n C h => erdos_19_le_ten V n C h.le

end Erdos19

#print axioms Erdos19.erdos_19_le_ten
