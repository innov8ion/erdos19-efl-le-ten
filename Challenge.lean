module

public import Mathlib

/-!
# The Erdős–Faber–Lovász conjecture for `n ≤ 10`

Erdős Problem #19 (the Erdős–Faber–Lovász conjecture): if a graph `G` is the union of `n` copies
of the complete graph `Kₙ`, any two of which share at most one vertex (so that they are
edge-disjoint), is the chromatic number of `G` equal to `n`? Kang, Kelly, Kühn, Methuku and Osthus
proved it for all sufficiently large `n`; Hindman (1981) verified it by computer for `n ≤ 10`.

The definitions below are those of google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/19.lean`, Apache-2.0), restated verbatim:

* `EFLConfig V n` is a family `A : Fin n → Finset V` of `n` vertex sets of size `n`, any two
  distinct ones meeting in at most one vertex, covering the vertex type `V`;
* `EFLConfig.graph` is their union graph: distinct vertices are adjacent exactly when some `A i`
  contains both.

`n ≤ χ(G)` always holds, since each `A i` is a clique of size `n`; the content is `χ(G) ≤ n`.
The theorem names match formal-conjectures (`lt_ten` is stated there; `le_ten` is proposed in
google-deepmind/formal-conjectures#8499).
-/

@[expose] public section

namespace Erdos19

open scoped Classical in
/-- A configuration of `n` pairwise edge-disjoint copies of $K_n$ covering the vertex type `V`. -/
structure EFLConfig (V : Type*) (n : ℕ) where
  /-- The vertex sets of the `n` cliques. -/
  A : Fin n → Finset V
  /-- Each clique has exactly `n` vertices. -/
  card_eq : ∀ i, (A i).card = n
  /-- Two different cliques share at most one vertex, i.e. they are edge-disjoint. -/
  inter_le : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1
  /-- Every vertex lies in one of the cliques. -/
  cover : ∀ v, ∃ i, v ∈ A i

namespace EFLConfig

variable {V : Type*} {n : ℕ} (C : EFLConfig V n)

/-- The union graph: distinct vertices are adjacent iff they lie in a common clique. -/
def graph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i, u ∈ C.A i ∧ v ∈ C.A i
  symm := ⟨fun _ _ ⟨h, i, hu, hv⟩ => ⟨h.symm, i, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end EFLConfig

open EFLConfig

/-- The Erdős–Faber–Lovász conjecture holds for `n < 10` (Hindman 1981). -/
theorem erdos_19.variants.lt_ten :
    ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n < 10 → C.graph.chromaticNumber = n := by
  sorry

/-- The Erdős–Faber–Lovász conjecture holds for `n ≤ 10` (Hindman 1981). -/
theorem erdos_19.variants.le_ten :
    ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n ≤ 10 → C.graph.chromaticNumber = n := by
  sorry

end Erdos19

end
