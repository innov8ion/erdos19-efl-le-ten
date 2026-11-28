module

public import Mathlib

/-!
# Colouring linear families on at most ten points: a kernel-checked classification

Lines are finite subsets of `Fin n`. A family is *linear* if two different lines share at most
one point. We show: if a list `R` of families (given as bitmasks) is closed under
"add one more line of minimal size, then relabel the points" (`closedB`), and every member of
`R`, completed by all point pairs it does not cover, has a proper `n`-colouring (`certB`),
then every linear family of lines with at least two points has a proper `n`-colouring.

Both hypotheses are Boolean computations that the kernel evaluates on explicit data.
-/

@[expose] public section

namespace Erdos19.Core

/-! ## Specification level -/

/-- A line on `n` points. -/
abbrev Line (n : ℕ) := Finset (Fin n)

/-- Two different lines share at most one point. -/
def Lin {n : ℕ} (L : Finset (Line n)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1

/-- The lines can be coloured with `n` colours so that intersecting lines differ. -/
def Col {n : ℕ} (E : Finset (Line n)) : Prop :=
  ∃ f : Line n → ℕ, (∀ a ∈ E, f a < n) ∧
    ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → f a ≠ f b

/-- A family together with every pair of points not inside one of its lines. -/
def comp {n : ℕ} (L : Finset (Line n)) : Finset (Line n) :=
  L ∪ Finset.univ.filter (fun p => p.card = 2 ∧ ∀ ℓ ∈ L, ¬ p ⊆ ℓ)

/-- Rename the points by a permutation. -/
def relabel {n : ℕ} (τ : Equiv.Perm (Fin n)) (L : Finset (Line n)) : Finset (Line n) :=
  L.image (fun s => s.map τ.toEmbedding)

lemma Col.mono {n : ℕ} {E E' : Finset (Line n)} (h : E ⊆ E') (hc : Col E') : Col E := by
  obtain ⟨f, h1, h2⟩ := hc
  exact ⟨f, fun a ha => h1 a (h ha), fun a ha b hb => h2 a (h ha) b (h hb)⟩

lemma relabel_relabel {n : ℕ} (τ τ' : Equiv.Perm (Fin n)) (L : Finset (Line n)) :
    relabel τ' (relabel τ L) = relabel (τ.trans τ') L := by
  ext s
  simp only [relabel, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by ext x; simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by ext x; simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply]⟩

lemma col_of_relabel {n : ℕ} (τ : Equiv.Perm (Fin n)) (L : Finset (Line n))
    (h : Col (comp (relabel τ L))) : Col (comp L) := by
  obtain ⟨f, h1, h2⟩ := h
  have key : ∀ a ∈ comp L, a.map τ.toEmbedding ∈ comp (relabel τ L) := by
    intro a ha
    simp only [comp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ha | ⟨hc, hn⟩
    · exact Or.inl (Finset.mem_image_of_mem _ ha)
    · refine Or.inr ⟨by simpa using hc, ?_⟩
      intro ℓ hℓ
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hℓ
      rw [Finset.map_subset_map]
      exact hn b hb
  refine ⟨fun a => f (a.map τ.toEmbedding), fun a ha => h1 _ (key a ha), ?_⟩
  intro a ha b hb hab hne
  refine h2 _ (key a ha) _ (key b hb) (fun h => hab (Finset.map_injective _ h)) ?_
  rw [← Finset.map_inter]
  exact Finset.map_nonempty.2 hne

/-- Every linear family of lines with at least three points can be relabelled into `R`, provided
`R` contains the empty family and is closed under adding a line of minimal size. -/
theorem classify {n : ℕ} (R : Finset (Line n) → Prop) (h0 : R ∅)
    (hstep : ∀ r, R r → ∀ c : Line n, 3 ≤ c.card → (∀ x ∈ r, c.card ≤ x.card) →
      (∀ x ∈ r, (c ∩ x).card ≤ 1) → ∃ τ, R (relabel τ (insert c r)))
    (L : Finset (Line n)) (hL : Lin L) (h3 : ∀ a ∈ L, 3 ≤ a.card) :
    ∃ τ, R (relabel τ L) := by
  induction hk : L.card generalizing L with
  | zero =>
    rw [Finset.card_eq_zero] at hk; subst hk
    exact ⟨1, by simpa [relabel] using h0⟩
  | succ k ih =>
    have hne : L.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨ℓ, hℓ, hmin⟩ := Finset.exists_min_image L Finset.card hne
    have hsub : L.erase ℓ ⊆ L := Finset.erase_subset _ _
    obtain ⟨τ, hτ⟩ := ih (L.erase ℓ) (fun a ha b hb => hL a (hsub ha) b (hsub hb))
      (fun a ha => h3 a (hsub ha)) (by rw [Finset.card_erase_of_mem hℓ]; omega)
    have hins : relabel τ L = insert (ℓ.map τ.toEmbedding) (relabel τ (L.erase ℓ)) := by
      rw [relabel, relabel, ← Finset.image_insert, Finset.insert_erase hℓ]
    obtain ⟨τ', hτ'⟩ := hstep _ hτ (ℓ.map τ.toEmbedding) (by simpa using h3 ℓ hℓ)
      (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        simpa using hmin y (hsub hy))
      (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        rw [← Finset.map_inter, Finset.card_map]
        exact hL ℓ hℓ y (hsub hy) (fun h => by rw [← h] at hy; simp at hy))
    exact ⟨τ.trans τ', by rw [← relabel_relabel, hins]; exact hτ'⟩

/-- Reduction to families of lines with at least three points, completed by pairs. -/
theorem col_of_large {n : ℕ}
    (hbig : ∀ L : Finset (Line n), Lin L → (∀ a ∈ L, 3 ≤ a.card) → Col (comp L))
    (E : Finset (Line n)) (hE : Lin E) (h2 : ∀ a ∈ E, 2 ≤ a.card) : Col E := by
  have hLE : E.filter (fun a => 3 ≤ a.card) ⊆ E := Finset.filter_subset _ _
  refine Col.mono ?_ (hbig (E.filter (fun a => 3 ≤ a.card))
    (fun a ha b hb => hE a (hLE ha) b (hLE hb)) (fun a ha => (Finset.mem_filter.1 ha).2))
  intro a ha
  simp only [comp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : 3 ≤ a.card
  · exact Or.inl ⟨ha, h⟩
  · right
    have h2a := h2 a ha
    refine ⟨by omega, ?_⟩
    rintro ℓ ⟨hℓ, hℓ3⟩ hsub
    have hne : a ≠ ℓ := by rintro rfl; exact h hℓ3
    have := hE a ha ℓ hℓ hne
    rw [Finset.inter_eq_left.2 hsub] at this
    omega

/-! ## Bitmasks -/

/-- The set of bit positions below `n` that are set in `m`. -/
def S (n m : ℕ) : Line n := Finset.univ.filter (fun i : Fin n => m.testBit i = true)

@[simp] lemma mem_S {n m : ℕ} {i : Fin n} : i ∈ S n m ↔ m.testBit i = true := by simp [S]

lemma S_and (n a b : ℕ) : S n (a &&& b) = S n a ∩ S n b := by
  ext i; simp [Nat.testBit_and]

lemma S_zero (n : ℕ) : S n 0 = ∅ := by ext i; simp

/-- Number of set bits among the lowest `k`. -/
def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => m % 2 + pc k (m / 2)

lemma card_S (n m : ℕ) : (S n m).card = pc n m := by
  induction n generalizing m with
  | zero => rw [pc, Finset.card_eq_zero]; ext i; exact i.elim0
  | succ k ih =>
    rw [pc, ← ih (m / 2), S, S, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    congr 1
    · rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.testBit_zero, h]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Nat.testBit_succ]

/-- The number whose `i`-th bit (for `i < k`) is `p (j + i)`. -/
def ofBitsFrom (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | j, k + 1 => Nat.bit (p j) (ofBitsFrom p (j + 1) k)

lemma testBit_ofBitsFrom (p : ℕ → Bool) (j k i : ℕ) :
    (ofBitsFrom p j k).testBit i = (decide (i < k) && p (j + i)) := by
  induction k generalizing j i with
  | zero => simp [ofBitsFrom]
  | succ k ih =>
    cases i with
    | zero => simp [ofBitsFrom]
    | succ i =>
      simp only [ofBitsFrom, Nat.testBit_bit_succ, ih]
      congr 2
      · simp
      · omega

/-- A bitmask for a given line. -/
noncomputable def mk {n : ℕ} (c : Line n) : ℕ :=
  ofBitsFrom (fun i => if h : i < n then decide ((⟨i, h⟩ : Fin n) ∈ c) else false) 0 n

lemma S_mk {n : ℕ} (c : Line n) : S n (mk c) = c := by
  ext i; simp [mk, testBit_ofBitsFrom, i.2]

lemma mk_lt {n : ℕ} (c : Line n) : mk c < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    simp only [mk, testBit_ofBitsFrom]
    simp [Nat.not_lt.2 hi]

/-! ## Kernel-friendly primitives

The Boolean checks below are evaluated by the kernel. They use the raw `Nat` operations, which
the kernel computes natively, and `force` to avoid recomputation.
-/

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma npow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

lemma blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  unfold Nat.blt; rw [Nat.ble_eq]; exact Iff.rfl

/-- Logically `f x`. The match makes the kernel evaluate `x` to a numeral first. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | k + 1 => f (k + 1)

@[simp] lemma force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- Bit `i` of `m`. -/
def tbB (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

lemma tbB_eq (m i : ℕ) : tbB m i = m.testBit i := by
  unfold tbB Nat.testBit
  rw [Bool.eq_iff_iff, Nat.beq_eq, bne_iff_ne, land_eq, shr_eq, Nat.and_one_is_mod,
    Nat.one_and_eq_mod_two]
  omega

/-- Table of the number of set bits of every `m < 1024`, four bits per entry. -/
def PT : ℕ :=
  0xA998988798878776988787768776766598878776877676658776766576656554988787768776766587767665766565548776766576656554766565546554544398878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332988787768776766587767665766565548776766576656554766565546554544387767665766565547665655465545443766565546554544365545443544343328776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322198878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

/-- Number of set bits of `m`, for `m < 1024`. -/
def pcT (m : ℕ) : ℕ := Nat.land (Nat.shiftRight PT (Nat.mul 4 m)) 15

lemma pcT_eq_pc : ∀ m < 1024, pcT m = pc 10 m := by decide +kernel

lemma pc_zero (k : ℕ) : pc k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pc, ih]

lemma pc_add (n k m : ℕ) (h : m < 2 ^ n) : pc (n + k) m = pc n m := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simpa using h
    subst this; simp [pc_zero]
  | succ n ih =>
    have h2 : m / 2 < 2 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at h; exact h
    rw [Nat.add_right_comm, pc, pc, ih (m / 2) h2]

lemma pcT_card {n m : ℕ} (hn : n ≤ 10) (hm : m < 2 ^ n) : pcT m = (S n m).card := by
  have h1024 : m < 1024 :=
    lt_of_lt_of_le hm (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [card_S, pcT_eq_pc m h1024, hk, pc_add n k m hm]

/-! ## Relabelling on bitmasks -/

/-- The `j`-th hexadecimal digit of `code`. -/
def dig (code j : ℕ) : ℕ := Nat.land (Nat.shiftRight code (Nat.mul 4 j)) 15

/-- Bit `j` of the result is bit `dig code j` of `m`. -/
def actF (n code m : ℕ) : ℕ := ofBitsFrom (fun j => tbB m (dig code j)) 0 n

/-- The set of the first `k` digits of `code`, as a bitmask. -/
def seenF (code : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.lor (seenF code k) (Nat.pow 2 (dig code k))

/-- The first `n` digits of `code` are exactly `0, …, n - 1` in some order. -/
def surjB (n code : ℕ) : Bool := Nat.beq (seenF code n) (2 ^ n - 1)

lemma testBit_seenF (code k i : ℕ) :
    (seenF code k).testBit i = true ↔ ∃ j < k, dig code j = i := by
  induction k with
  | zero => simp [seenF]
  | succ k ih =>
    simp only [seenF, lor_eq, npow_eq, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inl ⟨j, hj, h⟩
      · exact Or.inr h

lemma exists_perm (n code : ℕ) (h : surjB n code = true) :
    ∃ τ : Equiv.Perm (Fin n), ∀ m, S n (actF n code m) = (S n m).map τ.toEmbedding := by
  have hs : seenF code n = 2 ^ n - 1 := Nat.eq_of_beq_eq_true h
  have hlt : ∀ j < n, dig code j < n := by
    intro j hj
    have : (seenF code n).testBit (dig code j) = true := (testBit_seenF _ _ _).2 ⟨j, hj, rfl⟩
    rw [hs, Nat.testBit_two_pow_sub_one] at this
    simpa using this
  let g : Fin n → Fin n := fun j => ⟨dig code j, hlt j j.2⟩
  have hsurj : Function.Surjective g := by
    intro i
    have : (seenF code n).testBit i = true := by
      rw [hs, Nat.testBit_two_pow_sub_one]; simp
    obtain ⟨j, hj, hji⟩ := (testBit_seenF _ _ _).1 this
    exact ⟨⟨j, hj⟩, Fin.ext hji⟩
  have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨(Equiv.ofBijective g hbij).symm, fun m => ?_⟩
  ext i
  rw [Finset.mem_map_equiv]
  simp [actF, testBit_ofBitsFrom, tbB_eq, g]

/-! ## Families as lists of bitmasks -/

/-- The family described by a list of bitmasks. -/
def SS (n : ℕ) (r : List ℕ) : Finset (Line n) := (r.map (S n)).toFinset

lemma mem_SS {n : ℕ} {r : List ℕ} {s : Line n} : s ∈ SS n r ↔ ∃ m ∈ r, S n m = s := by
  simp [SS]

lemma SS_cons (n m : ℕ) (r : List ℕ) : SS n (m :: r) = insert (S n m) (SS n r) := by
  simp [SS]

lemma SS_congr {n : ℕ} {r t : List ℕ} (h : ∀ m, m ∈ r ↔ m ∈ t) : SS n r = SS n t := by
  ext s; simp [mem_SS, h]

lemma SS_map_act {n code : ℕ} (τ : Equiv.Perm (Fin n))
    (hτ : ∀ m, S n (actF n code m) = (S n m).map τ.toEmbedding) (r : List ℕ) :
    SS n (r.map (actF n code)) = relabel τ (SS n r) := by
  ext s
  simp only [mem_SS, relabel, Finset.mem_image, List.mem_map]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨S n m, ⟨m, hm, rfl⟩, (hτ m).symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨_, ⟨m, hm, rfl⟩, hτ m⟩

/-- A list of numbers as a bitmask (used only to compare lists as sets). -/
def bitset : List ℕ → ℕ
  | [] => 0
  | m :: l => Nat.lor (bitset l) (Nat.pow 2 m)

lemma testBit_bitset (l : List ℕ) (i : ℕ) : (bitset l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bitset]
  | cons m l ih =>
    simp only [bitset, lor_eq, npow_eq, Nat.testBit_or, Bool.or_eq_true, ih,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

lemma mem_iff_of_bitset_eq {r t : List ℕ} (h : bitset r = bitset t) (m : ℕ) :
    m ∈ r ↔ m ∈ t := by
  rw [← testBit_bitset, h, testBit_bitset]

/-! ## The closure check -/

/-- `c` may be added to `r`: it has at least three points, is no larger than any line of `r`,
and meets each line of `r` in at most one point. -/
def candF (r : List ℕ) (c : ℕ) : Bool :=
  force (pcT c) fun k =>
    Nat.ble 3 k && r.all (fun x => Nat.ble k (pcT x) && Nat.ble (pcT (Nat.land c x)) 1)

/-- The hint `entry` (a relabelling and an index into `R`) maps `c :: r` onto a member of `R`. -/
def stepF (n : ℕ) (R : List (List ℕ)) (r : List ℕ) (c entry : ℕ) : Bool :=
  force (Nat.div entry 8192) fun code =>
    surjB n code &&
      match R[Nat.mod entry 8192]? with
      | some t => Nat.beq (bitset ((c :: r).map (actF n code))) (bitset t)
      | none => false

/-- `p a k` holds for every element `a` at position `k` (counting from the given start). -/
def allIdx {α : Type} (p : α → ℕ → Bool) : List α → ℕ → Bool
  | [], _ => true
  | a :: l, k => p a k && allIdx p l (k + 1)

lemma allIdx_spec {α : Type} {p : α → ℕ → Bool} :
    ∀ {l : List α} {k : ℕ}, allIdx p l k = true → ∀ a ∈ l, ∃ i, p a i = true
  | [], _, _, a, ha => by simp at ha
  | b :: l, k, h, a, ha => by
    simp only [allIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨k, h.1⟩
    · exact allIdx_spec h.2 a ha

/-- The `k`-th 64-bit block of `hp`. -/
def ent (hp k : ℕ) : ℕ := Nat.land (Nat.shiftRight hp (Nat.mul 64 k)) 18446744073709551615

/-! ## The colouring check -/

/-- All two-point bitmasks on `n` points. -/
def pairsL (n : ℕ) : List ℕ :=
  (List.range n).flatMap (fun i => (List.range i).map (fun j => Nat.lor (Nat.pow 2 i) (Nat.pow 2 j)))

/-- The lines of `r` followed by the pairs not inside a line of `r`. -/
def linesL (n : ℕ) (r : List ℕ) : List ℕ :=
  r ++ (pairsL n).filter (fun p => force p fun p' => r.all (fun x => !Nat.beq (Nat.land p' x) p'))

/-- Attach to the `k`-th line the `k`-th hexadecimal digit of `cert` as its colour. -/
def withCol (cert : ℕ) : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | m :: l, k => force m fun m' => force (dig cert k) fun c => (m', c) :: withCol cert l (k + 1)

/-- Two coloured lines are compatible: disjoint, or differently coloured. -/
def okB (x y : ℕ × ℕ) : Bool := Nat.beq (Nat.land x.1 y.1) 0 || !Nat.beq x.2 y.2

/-- All colours are below `n` and any two coloured lines are compatible. -/
def pairwiseB (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: l => Nat.blt x.2 n && l.all (okB x) && pairwiseB n l

/-- `cert` encodes a proper `n`-colouring of `linesL n r`. -/
def certB (n : ℕ) (r : List ℕ) (cert : ℕ) : Bool :=
  pairwiseB n (withCol cert (linesL n r) 0)

lemma okB_iff (x y : ℕ × ℕ) : okB x y = true ↔ (x.1 &&& y.1 = 0 ∨ x.2 ≠ y.2) := by
  unfold okB
  rw [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Nat.ne_of_beq_eq_false h)
  · rintro (h | h)
    · exact Or.inl h
    · right
      cases hb : Nat.beq x.2 y.2 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma okB_symm {x y : ℕ × ℕ} (h : okB x y = true) : okB y x = true := by
  rw [okB_iff] at h ⊢
  rw [Nat.land_comm]
  exact h.imp id Ne.symm

lemma pairwiseB_spec {n : ℕ} : ∀ {l : List (ℕ × ℕ)}, pairwiseB n l = true →
    (∀ x ∈ l, x.2 < n) ∧ ∀ x ∈ l, ∀ y ∈ l, x ≠ y → okB x y = true
  | [], _ => by simp
  | a :: l, h => by
    simp only [pairwiseB, Bool.and_eq_true, blt_iff, List.all_eq_true] at h
    obtain ⟨⟨ha, hal⟩, hl⟩ := h
    obtain ⟨ih1, ih2⟩ := pairwiseB_spec hl
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact ih1 x hx
    · intro x hx y hy hxy
      rcases List.mem_cons.1 hx with hxa | hx' <;> rcases List.mem_cons.1 hy with hya | hy'
      · exact absurd (hxa.trans hya.symm) hxy
      · rw [hxa]; exact hal y hy'
      · rw [hya]; exact okB_symm (hal x hx')
      · exact ih2 x hx' y hy' hxy

lemma mem_withCol (cert : ℕ) : ∀ (l : List ℕ) (k m : ℕ), m ∈ l → ∃ c, (m, c) ∈ withCol cert l k
  | [], _, _, h => by simp at h
  | a :: l, k, m, h => by
    simp only [withCol, force_eq]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨c, hc⟩ := mem_withCol cert l (k + 1) m h
      exact ⟨c, List.mem_cons_of_mem _ hc⟩

lemma mem_pairsL {n i j : ℕ} (hj : j < i) (hi : i < n) : 2 ^ i ||| 2 ^ j ∈ pairsL n := by
  simp only [pairsL, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨i, hi, j, hj, rfl⟩

lemma S_pair {n : ℕ} (i j : Fin n) : S n (2 ^ (i : ℕ) ||| 2 ^ (j : ℕ)) = {i, j} := by
  ext k
  simp only [mem_S, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr (Fin.ext h.symm)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem col_of_certB (n : ℕ) (r : List ℕ) (cert : ℕ) (h : certB n r cert = true) :
    Col (comp (SS n r)) := by
  obtain ⟨hlt, hpw⟩ := pairwiseB_spec h
  have hex : ∀ s ∈ comp (SS n r), ∃ x ∈ withCol cert (linesL n r) 0, S n x.1 = s := by
    intro s hs
    have : ∃ m ∈ linesL n r, S n m = s := by
      simp only [comp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases hs with hs | ⟨hc, hn⟩
      · obtain ⟨m, hm, rfl⟩ := mem_SS.1 hs
        exact ⟨m, List.mem_append_left _ hm, rfl⟩
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
        have main : ∀ a b : Fin n, (b : ℕ) < a → (∀ ℓ ∈ SS n r, ¬ ({a, b} : Line n) ⊆ ℓ) →
            ∃ m ∈ linesL n r, S n m = {a, b} := by
          intro a b hba hn
          refine ⟨2 ^ (a : ℕ) ||| 2 ^ (b : ℕ), List.mem_append_right _
            (List.mem_filter.2 ⟨mem_pairsL hba a.2, ?_⟩), S_pair a b⟩
          simp only [force_eq, List.all_eq_true, Bool.not_eq_true', land_eq]
          intro x hx
          cases hb : Nat.beq ((2 ^ (a : ℕ) ||| 2 ^ (b : ℕ)) &&& x) (2 ^ (a : ℕ) ||| 2 ^ (b : ℕ)) with
          | false => rfl
          | true =>
            exfalso
            have hxe := Nat.eq_of_beq_eq_true hb
            apply hn (S n x) (mem_SS.2 ⟨x, hx, rfl⟩)
            have : S n (2 ^ (a : ℕ) ||| 2 ^ (b : ℕ)) ∩ S n x =
                S n (2 ^ (a : ℕ) ||| 2 ^ (b : ℕ)) := by
              rw [← S_and, hxe]
            rw [← S_pair a b]
            exact Finset.inter_eq_left.1 this
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hlt'
        · obtain ⟨m, hm, hS⟩ := main b a hlt' (by rwa [Finset.pair_comm])
          exact ⟨m, hm, by rw [hS, Finset.pair_comm]⟩
        · exact main a b hlt' hn
    obtain ⟨m, hm, rfl⟩ := this
    obtain ⟨c, hc⟩ := mem_withCol cert _ 0 m hm
    exact ⟨(m, c), hc, rfl⟩
  choose! g hg1 hg2 using hex
  refine ⟨fun s => (g s).2, fun a ha => hlt _ (hg1 a ha), ?_⟩
  intro a ha b hb hab hne
  have hgne : g a ≠ g b := fun h => hab (by rw [← hg2 a ha, ← hg2 b hb, h])
  rcases (okB_iff _ _).1 (hpw _ (hg1 a ha) _ (hg1 b hb) hgne) with h0 | h1
  · exfalso
    rw [← hg2 a ha, ← hg2 b hb, ← S_and, h0, S_zero] at hne
    exact Finset.not_nonempty_empty hne
  · exact h1

/-! ## Rows and the main reduction -/

/-- The check for one row `(r, hints, certificate)`: the lines of `r` are bitmasks below `2 ^ n`;
every candidate extension of `r` is relabelled into `R` by its hint; and the certificate is a
proper `n`-colouring of `r` completed by pairs. -/
def rowF (n : ℕ) (R : List (List ℕ)) (row : List ℕ × ℕ × ℕ) : Bool :=
  row.1.all (fun x => Nat.blt x (2 ^ n)) &&
    (force row.2.1 fun hp =>
      allIdx (fun c k => stepF n R row.1 c (ent hp k))
        ((List.range (2 ^ n)).filter (candF row.1)) 0) &&
    certB n row.1 row.2.2

theorem classify_of_rows (n : ℕ) (hn : n ≤ 10) (R : List (List ℕ))
    (D : List (List ℕ × ℕ × ℕ)) (hR : D.map Prod.fst = R) (h0 : [] ∈ R)
    (hD : D.all (rowF n R) = true) (L : Finset (Line n)) (hL : Lin L)
    (h3 : ∀ a ∈ L, 3 ≤ a.card) :
    ∃ τ, ∃ rl ∈ R, SS n rl = relabel τ L := by
  refine classify (fun r => ∃ rl ∈ R, SS n rl = r) ⟨[], h0, by simp [SS]⟩ ?_ L hL h3
  rintro _ ⟨rl, hrl, rfl⟩ c hc3 hmin hlin
  rw [← hR] at hrl
  obtain ⟨⟨rl', hp, cert⟩, hrow, hrl'⟩ := List.mem_map.1 hrl
  simp only at hrl'; subst hrl'
  have hrowF := List.all_eq_true.1 hD _ hrow
  simp only [rowF, force_eq, Bool.and_eq_true, List.all_eq_true, blt_iff] at hrowF
  obtain ⟨⟨hbd, hall⟩, -⟩ := hrowF
  have hcand : candF rl' (mk c) = true := by
    simp only [candF, force_eq, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, land_eq]
    refine ⟨by rw [pcT_card hn (mk_lt c), S_mk]; exact hc3, fun x hx => ⟨?_, ?_⟩⟩
    · rw [pcT_card hn (mk_lt c), pcT_card hn (hbd x hx), S_mk]
      exact hmin _ (mem_SS.2 ⟨x, hx, rfl⟩)
    · rw [pcT_card hn (lt_of_le_of_lt Nat.and_le_left (mk_lt c)), S_and, S_mk]
      exact hlin _ (mem_SS.2 ⟨x, hx, rfl⟩)
  have hmem : mk c ∈ (List.range (2 ^ n)).filter (candF rl') :=
    List.mem_filter.2 ⟨List.mem_range.2 (mk_lt c), hcand⟩
  obtain ⟨k, hk⟩ := allIdx_spec hall _ hmem
  generalize ent hp k = e at hk
  simp only [stepF, force_eq, Bool.and_eq_true] at hk
  obtain ⟨hs, hm⟩ := hk
  obtain ⟨τ, hτ⟩ := exists_perm n _ hs
  refine ⟨τ, ?_⟩
  cases hRj : (D.map Prod.fst)[Nat.mod e 8192]? with
  | none => rw [hR] at hRj; rw [hRj] at hm; exact absurd hm (by simp)
  | some t =>
    have hRj' := hRj
    rw [hR] at hRj'
    rw [hRj'] at hm
    have hb : bitset ((mk c :: rl').map (actF n (Nat.div e 8192))) = bitset t :=
      Nat.eq_of_beq_eq_true hm
    refine ⟨t, hR ▸ List.mem_of_getElem? hRj, ?_⟩
    rw [← SS_congr (mem_iff_of_bitset_eq hb), SS_map_act τ hτ, SS_cons, S_mk]

/-- If every row passes the check, every linear family of lines with at least two points on
`n ≤ 10` points has a proper `n`-colouring. -/
theorem col_of_rows (n : ℕ) (hn : n ≤ 10) (R : List (List ℕ))
    (D : List (List ℕ × ℕ × ℕ)) (hR : D.map Prod.fst = R) (h0 : [] ∈ R)
    (hD : D.all (rowF n R) = true)
    (E : Finset (Line n)) (hE : Lin E) (hE2 : ∀ a ∈ E, 2 ≤ a.card) : Col E := by
  refine col_of_large (fun L hL h3 => ?_) E hE hE2
  obtain ⟨τ, rl, hrl, hr⟩ := classify_of_rows n hn R D hR h0 hD L hL h3
  apply col_of_relabel τ
  rw [← hr]
  rw [← hR] at hrl
  obtain ⟨⟨rl', hp, cert⟩, hrow, hrl'⟩ := List.mem_map.1 hrl
  simp only at hrl'; subst hrl'
  have hrowF := List.all_eq_true.1 hD _ hrow
  simp only [rowF, Bool.and_eq_true] at hrowF
  exact col_of_certB n rl' cert hrowF.2

/-! ## Combining chunk checks -/

theorem all_cons_of {α : Type} {g : α → Bool} {a : α} {l : List α}
    (h1 : g a = true) (h2 : l.all g = true) : (a :: l).all g = true := by
  simp [List.all_cons, h1, h2]

theorem all_flatten_of {α : Type} {p : α → Bool} :
    ∀ {Ds : List (List α)}, Ds.all (fun d => d.all p) = true → Ds.flatten.all p = true
  | [], _ => rfl
  | d :: ds, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [List.flatten_cons, List.all_append, h.1, all_flatten_of h.2]

/-- Entrywise comparison of two lists, written so that the kernel evaluates it iteratively. -/
def eqLL : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a = b) && eqLL as bs
  | _, _ => false

theorem eq_of_eqLL : ∀ {l m : List (List ℕ)}, eqLL l m = true → l = m
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqLL, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, eq_of_eqLL h.2]
  | [], _ :: _, h => by simp [eqLL] at h
  | _ :: _, [], h => by simp [eqLL] at h

end Erdos19.Core

end
