module

public import Erdos19LeTen.Main
public import Erdos19LeTen.Data10.Col

/-!
# Erdős Problem 19 for `n ≤ 10`

Hindman's 1981 paper (Canad. J. Math. 33, 563–570, p. 569) reports a computer verification that
covers every configuration in which the vertices lying in at least three of the copies of `Kₙ`
meet at most ten of the copies, and so in particular `n ≤ 10` (as Kirchweger, Peitl and Szeider,
SAT 2023, also describe it). Romero and Alonso-Pecina (2014) extended the verification to
`n ≤ 12`. formal-conjectures states the case `n < 10` as `Erdos19.erdos_19.variants.lt_ten`.

The case `n = 10` follows from the same kernel-checked classification as `n < 10`: the 5250
linear families of lines with at least three points on ten points (`Erdos19.Core.R10`), each
with a proper 10-colouring of the family completed by pairs.
-/

public section

namespace Erdos19

open EFLConfig

/-- The Erdős–Faber–Lovász conjecture holds for `n ≤ 10`. -/
theorem erdos_19.variants.le_ten :
    ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n ≤ 10 → C.graph.chromaticNumber = n := by
  intro V n C hn
  rcases Nat.lt_or_eq_of_le hn with h | rfl
  · exact erdos_19.variants.lt_ten V n C h
  · refine le_antisymm ?_ C.le_chromaticNumber
    apply SimpleGraph.Colorable.chromaticNumber_le
    exact colorable_of_col C Core.col10

end Erdos19

end
