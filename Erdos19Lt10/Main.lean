import FormalConjectures.ErdosProblems.«19»
import Erdos19Lt10.Data

/-!
# Erdős Problem 19 for `n < 10`

The Erdős–Faber–Lovász conjecture for fewer than ten cliques (Hindman 1981). Each shared vertex
is replaced by the set of cliques containing it. These sets form a linear family of lines on
`n` points, and a proper `n`-colouring of that family colours the shared vertices
(`EFLConfig.colorable_of_sharedColoring` does the rest). The colouring exists by the
kernel-checked classification in `Erdos19Lt10.Core` and `Erdos19Lt10.Data`.
-/

namespace Erdos19

open EFLConfig

/-- An `n`-colouring of every linear family of lines on `n` points colours every configuration
of `n` cliques. -/
theorem colorable_of_col {V : Type} {n : ℕ} (C : EFLConfig V n)
    (hcol : ∀ E : Finset (Finset (Fin n)), Core.Lin E → (∀ a ∈ E, 2 ≤ a.card) → Core.Col E) :
    C.graph.Colorable n := by
  classical
  let Sv : V → Finset (Fin n) := fun v => Finset.univ.filter (fun i => v ∈ C.A i)
  have hSv : ∀ v i, i ∈ Sv v ↔ v ∈ C.A i := by intro v i; simp [Sv]
  have hinj : ∀ u v, C.IsShared u → Sv u = Sv v → u = v := by
    rintro u v ⟨i, j, hij, hi, hj⟩ h
    have hvi : v ∈ C.A i := (hSv v i).1 (h ▸ (hSv u i).2 hi)
    have hvj : v ∈ C.A j := (hSv v j).1 (h ▸ (hSv u j).2 hj)
    exact Finset.card_le_one.1 (C.inter_le i j hij) u (Finset.mem_inter.2 ⟨hi, hj⟩) v
      (Finset.mem_inter.2 ⟨hvi, hvj⟩)
  have hsh : ∀ v, v ∈ C.sharedSet ↔ C.IsShared v := by
    intro v
    simp only [EFLConfig.sharedSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    exact ⟨fun h => h.2, fun h => ⟨C.cover v, h⟩⟩
  have hE : Core.Lin (C.sharedSet.image Sv) := by
    intro a ha b hb hab
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    rw [Finset.mem_inter, hSv, hSv] at hi hj
    have : u = v := Finset.card_le_one.1 (C.inter_le i j hij) u
      (Finset.mem_inter.2 ⟨hi.1, hj.1⟩) v (Finset.mem_inter.2 ⟨hi.2, hj.2⟩)
    exact hab (by rw [this])
  have hE2 : ∀ a ∈ C.sharedSet.image Sv, 2 ≤ a.card := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i, j, hij, hi, hj⟩ := (hsh u).1 hu
    exact Finset.one_lt_card.2 ⟨i, (hSv u i).2 hi, j, (hSv u j).2 hj, hij⟩
  obtain ⟨f, hf1, hf2⟩ := hcol _ hE hE2
  let c : V → Fin n := fun v =>
    if h : f (Sv v) < n then ⟨f (Sv v), h⟩ else Classical.choose (C.cover v)
  refine C.colorable_of_sharedColoring c ?_
  intro i u v hu hv su sv huv
  by_contra hne
  have hmu : Sv u ∈ C.sharedSet.image Sv := Finset.mem_image_of_mem _ ((hsh u).2 su)
  have hmv : Sv v ∈ C.sharedSet.image Sv := Finset.mem_image_of_mem _ ((hsh v).2 sv)
  have hint : (Sv u ∩ Sv v).Nonempty :=
    ⟨i, Finset.mem_inter.2 ⟨(hSv u i).2 hu, (hSv v i).2 hv⟩⟩
  have hfne := hf2 _ hmu _ hmv (fun h => hne (hinj u v su h)) hint
  simp only [c, dif_pos (hf1 _ hmu), dif_pos (hf1 _ hmv)] at huv
  exact hfne (congrArg Fin.val huv)

/-- Hindman's theorem: the Erdős–Faber–Lovász conjecture holds for `n < 10`. -/
theorem solution :
    ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n < 10 → C.graph.chromaticNumber = n := by
  intro V n C hn
  refine le_antisymm ?_ C.le_chromaticNumber
  apply SimpleGraph.Colorable.chromaticNumber_le
  apply colorable_of_col C
  interval_cases n
  · exact Core.col0
  · exact Core.col1
  · exact Core.col2
  · exact Core.col3
  · exact Core.col4
  · exact Core.col5
  · exact Core.col6
  · exact Core.col7
  · exact Core.col8
  · exact Core.col9

example : @solution = @Erdos19.erdos_19.variants.lt_ten := rfl

end Erdos19

#print axioms Erdos19.solution
