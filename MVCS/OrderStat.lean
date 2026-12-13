import Mathlib

/-!
# Order statistics of a finite family of real numbers

The paper uses two order statistics:

* `σ_r {a_i}` – the `r`-th **largest** value of `a_1, …, a_n` (MVCS objective, Prop. 2.1);
* `q̂_α` – the `⌈(1-α)(n+1)⌉`-th **smallest** calibration score (split conformal, Lemma 4.1).

Both are instances of a single object `kthSmallest m a` (the `m`-th smallest value, counted
with multiplicity), because the `r`-th largest of `n` numbers is the `(n - r + 1)`-th smallest.

Instead of sorting lists we *characterise* the order statistic by the counting property used
verbatim in the paper's proofs:

`kthSmallest m a ≤ ν  ↔  m ≤ #{i | a i ≤ ν}`     (`kthSmallest_le_iff`)

From this single equivalence we derive everything else (attainment, strict count,
positive homogeneity, …).
-/

open Finset

namespace MVCS

variable {ι : Type*} [Fintype ι]

/-- `countLE a t = #{i | a i ≤ t}`. -/
noncomputable def countLE (a : ι → ℝ) (t : ℝ) : ℕ := (univ.filter fun i => a i ≤ t).card

/-- `countLT a t = #{i | a i < t}`. -/
noncomputable def countLT (a : ι → ℝ) (t : ℝ) : ℕ := (univ.filter fun i => a i < t).card

lemma countLE_mono (a : ι → ℝ) {s t : ℝ} (h : s ≤ t) : countLE a s ≤ countLE a t := by
  unfold countLE
  exact card_le_card (fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith)

lemma countLT_mono (a : ι → ℝ) {s t : ℝ} (h : s ≤ t) : countLT a s ≤ countLT a t := by
  unfold countLT
  exact card_le_card (fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith)

/-- Candidate values for the `m`-th smallest element. -/
noncomputable def kthCandidates (m : ℕ) (a : ι → ℝ) : Finset ℝ :=
  (univ.image a).filter fun t => m ≤ countLE a t

/-- The `m`-th smallest value of the family `a` (with multiplicity).
Junk value `0` when `m = 0` or `m > card ι` (never used in that regime). -/
noncomputable def kthSmallest (m : ℕ) (a : ι → ℝ) : ℝ :=
  if h : (kthCandidates m a).Nonempty then (kthCandidates m a).min' h else 0

/-- The `r`-th largest value `σ_r {a_i}` of the paper, i.e. the `(n - r + 1)`-th smallest. -/
noncomputable def rthLargest (r : ℕ) (a : ι → ℝ) : ℝ :=
  kthSmallest (Fintype.card ι - r + 1) a

/-- Key technical lemma: if at least `m ≥ 1` entries are `≤ ν`, then the largest such entry
`t` satisfies `t ≤ ν` and `#{a i ≤ t} = #{a i ≤ ν}`. -/
lemma exists_value_le_with_same_count {m : ℕ} (hm1 : 1 ≤ m) (a : ι → ℝ) {ν : ℝ}
    (hν : m ≤ countLE a ν) :
    ∃ i, a i ≤ ν ∧ countLE a (a i) = countLE a ν := by
  have hne : (univ.filter fun i => a i ≤ ν).Nonempty := by
    rw [← card_pos]; unfold countLE at hν; omega
  obtain ⟨j, hj, hjmax⟩ := exists_max_image (univ.filter fun i => a i ≤ ν) a hne
  have hjν : a j ≤ ν := (mem_filter.1 hj).2
  refine ⟨j, hjν, ?_⟩
  unfold countLE
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hi; linarith
  · intro hi; exact hjmax i (by simp [hi])

lemma kthCandidates_nonempty {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι)
    (a : ι → ℝ) : (kthCandidates m a).Nonempty := by
  have hι : (univ : Finset ι).Nonempty := by
    rw [← card_pos, card_univ]; omega
  obtain ⟨j, -, hjmax⟩ := exists_max_image univ a hι
  refine ⟨a j, mem_filter.2 ⟨mem_image_of_mem a (mem_univ j), ?_⟩⟩
  have : (univ.filter fun i => a i ≤ a j) = univ := by
    ext i; simp [hjmax i (mem_univ i)]
  simp only [countLE, this, card_univ]
  exact hmn

lemma kthSmallest_mem_candidates {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι)
    (a : ι → ℝ) : kthSmallest m a ∈ kthCandidates m a := by
  have h := kthCandidates_nonempty hm1 hmn a
  simp only [kthSmallest, h, dite_true]
  exact min'_mem _ h

/-- The order statistic is one of the values. -/
lemma kthSmallest_mem_range {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι)
    (a : ι → ℝ) : ∃ i, a i = kthSmallest m a := by
  have h := kthSmallest_mem_candidates hm1 hmn a
  simp only [kthCandidates, mem_filter, mem_image, mem_univ, true_and] at h
  exact h.1

/-- **Characterisation of the `m`-th smallest value** (used in every proof of the paper):
`q ≤ ν ↔ at least m of the a_i are ≤ ν`. -/
theorem kthSmallest_le_iff {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι)
    (a : ι → ℝ) (ν : ℝ) : kthSmallest m a ≤ ν ↔ m ≤ countLE a ν := by
  have hne := kthCandidates_nonempty hm1 hmn a
  constructor
  · intro h
    have hmem := kthSmallest_mem_candidates hm1 hmn a
    have h1 : m ≤ countLE a (kthSmallest m a) := (mem_filter.1 hmem).2
    exact h1.trans (countLE_mono a h)
  · intro h
    obtain ⟨i, hiν, hcount⟩ := exists_value_le_with_same_count hm1 a h
    have hi : a i ∈ kthCandidates m a :=
      mem_filter.2 ⟨mem_image_of_mem a (mem_univ i), by rw [hcount]; exact h⟩
    have : kthSmallest m a ≤ a i := by
      simp only [kthSmallest, hne, dite_true]
      exact min'_le _ _ hi
    linarith

/-- At least `m` entries are `≤` the `m`-th smallest value. -/
lemma le_countLE_kthSmallest {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι)
    (a : ι → ℝ) : m ≤ countLE a (kthSmallest m a) :=
  (kthSmallest_le_iff hm1 hmn a _).1 le_rfl

/-- Fewer than `m` entries are `<` the `m`-th smallest value. -/
lemma countLT_kthSmallest_lt {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι)
    (a : ι → ℝ) : countLT a (kthSmallest m a) < m := by
  by_contra hcon
  push Not at hcon
  set q := kthSmallest m a with hq
  -- the largest entry strictly below `q`
  have hne : (univ.filter fun i => a i < q).Nonempty := by
    rw [← card_pos]; unfold countLT at hcon; omega
  obtain ⟨j, hj, hjmax⟩ := exists_max_image (univ.filter fun i => a i < q) a hne
  have hjq : a j < q := (mem_filter.1 hj).2
  have hsame : countLE a (a j) = countLT a q := by
    unfold countLE countLT
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hi; linarith
    · intro hi; exact hjmax i (by simp [hi])
  have : q ≤ a j := (kthSmallest_le_iff hm1 hmn a _).2 (by rw [hsame]; exact hcon)
  linarith

/-- If all values are nonnegative, so is the order statistic. -/
lemma kthSmallest_nonneg {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) : 0 ≤ kthSmallest m a := by
  obtain ⟨i, hi⟩ := kthSmallest_mem_range hm1 hmn a
  rw [← hi]; exact ha i

/-- **Positive homogeneity** of order statistics: `q_m(c·a) = c · q_m(a)` for `c > 0`. -/
theorem kthSmallest_smul {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι)
    (a : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    kthSmallest m (fun i => c * a i) = c * kthSmallest m a := by
  have hcount : ∀ t, countLE (fun i => c * a i) (c * t) = countLE a t := by
    intro t
    unfold countLE
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact mul_le_mul_iff_of_pos_left hc
  apply le_antisymm
  · rw [kthSmallest_le_iff hm1 hmn, hcount]
    exact le_countLE_kthSmallest hm1 hmn a
  · have h1 : kthSmallest m a ≤ kthSmallest m (fun i => c * a i) / c := by
      rw [kthSmallest_le_iff hm1 hmn]
      have := le_countLE_kthSmallest hm1 hmn (fun i => c * a i)
      have heq : c * (kthSmallest m (fun i => c * a i) / c) =
          kthSmallest m (fun i => c * a i) := by field_simp
      rw [← hcount, heq]
      exact this
    rw [le_div_iff₀ hc] at h1
    linarith

/-! ### The `r`-th largest value -/

section rthLargest

variable {r : ℕ}

lemma rthLargest_index_bounds (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card ι) :
    1 ≤ Fintype.card ι - r + 1 ∧ Fintype.card ι - r + 1 ≤ Fintype.card ι := by
  omega

/-- The counting characterisation of `σ_r` used in the proof of Prop. 2.1:
`σ_r{a_i} ≤ ν ↔ #{i | a_i ≤ ν} ≥ n - r + 1`. -/
theorem rthLargest_le_iff (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card ι) (a : ι → ℝ) (ν : ℝ) :
    rthLargest r a ≤ ν ↔ Fintype.card ι - r + 1 ≤ countLE a ν := by
  obtain ⟨h1, h2⟩ := rthLargest_index_bounds (ι := ι) hr1 hrn
  exact kthSmallest_le_iff h1 h2 a ν

theorem rthLargest_smul (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card ι) (a : ι → ℝ) {c : ℝ}
    (hc : 0 < c) : rthLargest r (fun i => c * a i) = c * rthLargest r a := by
  obtain ⟨h1, h2⟩ := rthLargest_index_bounds (ι := ι) hr1 hrn
  exact kthSmallest_smul h1 h2 a hc

theorem rthLargest_nonneg (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card ι) {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) : 0 ≤ rthLargest r a := by
  obtain ⟨h1, h2⟩ := rthLargest_index_bounds (ι := ι) hr1 hrn
  exact kthSmallest_nonneg h1 h2 ha

end rthLargest

end MVCS
