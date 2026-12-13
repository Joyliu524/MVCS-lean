import MVCS.OrderStat

/-!
# Lemma 4.1 (MVCS finite-sample guarantee) — split conformal coverage

Setting.  The proper training set `D₁` is used to fit `f_θ`, `M(·)`, `p`; conditionally on
`D₁` these are *fixed*, hence the nonconformity score
`s(x, y) = ‖M(x) (y - f_θ(x))‖_p` is a fixed measurable function.  Write
`S₀, …, S_{n-1}` for the calibration scores and `S_n` for the test score
(indices `Fin (n+1)`, the test point is `Fin.last n`).

The conformal threshold is `qhat = ⌈(1-α)(n+1)⌉`-th smallest calibration score and the
prediction set is `C(x) = {y | s(x, y) ≤ qhat}`, so `Y_{n+1} ∈ C(X_{n+1}) ↔ S_n ≤ qhat`.

The formal proof is split into

1. a **deterministic rank lemma** (`test_le_quantile_iff_rank_lt`):
   `S_n ≤ qhat ↔ #{i | S_i < S_n} < m` (no assumption on ties);
2. a **deterministic counting lemma** (`card_rank_lt_eq`): if the `n+1` scores are pairwise
   distinct, exactly `m` indices have rank `< m`;
3. a **probabilistic symmetry argument** (`coverage_eq_of_exchangeable`): under exchangeability
   all `n+1` events `{rank_j < m}` have the same probability, and their indicators sum to `m`,
   so `P(S_n ≤ qhat) = m / (n+1)`;
4. the arithmetic of `m = ⌈(1-α)(n+1)⌉` (`coverage_bounds`):
   `1 - α ≤ m/(n+1) < 1 - α + 1/(n+1)`.

We work under **exchangeability** of the score vector, which is implied by the paper's
i.i.d. assumption (and is what the rank argument really needs).
-/

open Finset MeasureTheory
open scoped Matrix

namespace MVCS

variable {n : ℕ}

/-- Calibration part of a score vector. -/
def calib (x : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => x i.castSucc

/-- Conformal threshold: `m`-th smallest calibration score. -/
noncomputable def conformalQuantile (m : ℕ) (x : Fin (n + 1) → ℝ) : ℝ :=
  kthSmallest m (calib x)

/-- Strict rank of coordinate `j`: number of coordinates strictly smaller than `x j`. -/
noncomputable def rank (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℕ :=
  (univ.filter fun i => x i < x j).card

/-! ### Step 1: coverage event = rank event -/

lemma rank_last_eq_countLT (x : Fin (n + 1) → ℝ) :
    rank x (Fin.last n) = countLT (calib x) (x (Fin.last n)) := by
  unfold rank countLT calib
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp

/-- **Deterministic rank lemma.** The test score is below the conformal threshold iff fewer
than `m` scores are strictly smaller than it. -/
theorem test_le_quantile_iff_rank_lt {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (x : Fin (n + 1) → ℝ) :
    x (Fin.last n) ≤ conformalQuantile m x ↔ rank x (Fin.last n) < m := by
  have hmn' : m ≤ Fintype.card (Fin n) := by simpa using hmn
  rw [rank_last_eq_countLT]
  unfold conformalQuantile
  set q := kthSmallest m (calib x)
  constructor
  · intro h
    exact lt_of_le_of_lt (countLT_mono _ h) (countLT_kthSmallest_lt hm1 hmn' _)
  · intro h
    by_contra hcon
    push Not at hcon
    -- `{S_i ≤ q} ⊆ {S_i < S_n}` hence `m ≤ #{S_i ≤ q} ≤ #{S_i < S_n} < m`
    have h1 : m ≤ countLE (calib x) q := le_countLE_kthSmallest hm1 hmn' _
    have h2 : countLE (calib x) q ≤ countLT (calib x) (x (Fin.last n)) := by
      unfold countLE countLT
      exact card_le_card (fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith)
    omega

/-! ### Step 2: exactly `m` indices have rank `< m` when there are no ties -/

lemma rank_lt_rank {x : Fin (n + 1) → ℝ} {i j : Fin (n + 1)} (h : x i < x j) :
    rank x i < rank x j := by
  unfold rank
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp⟩
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    linarith

lemma rank_injective {x : Fin (n + 1) → ℝ} (hx : Function.Injective x) :
    Function.Injective (rank x) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (hx.ne hne) with h | h
  · exact absurd hij (rank_lt_rank h).ne
  · exact absurd hij (rank_lt_rank h).ne'

lemma rank_lt_card (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : rank x j < n + 1 := by
  unfold rank
  calc (univ.filter fun i => x i < x j).card < (univ : Finset (Fin (n + 1))).card := by
        apply card_lt_card
        rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
        exact ⟨j, mem_univ j, by simp⟩
    _ = n + 1 := by simp

/-- Ranks of pairwise distinct scores are a permutation of `{0, …, n}`. -/
lemma image_rank_eq_range {x : Fin (n + 1) → ℝ} (hx : Function.Injective x) :
    univ.image (rank x) = range (n + 1) := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    exact mem_range.2 (rank_lt_card x j)
  · rw [card_image_of_injective _ (rank_injective hx)]
    simp

/-- **Counting lemma.** Without ties, exactly `m` of the `n+1` indices have rank `< m`. -/
theorem card_rank_lt_eq {m : ℕ} (hm : m ≤ n + 1) {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) : (univ.filter fun j => rank x j < m).card = m := by
  have hinj := rank_injective hx
  calc (univ.filter fun j => rank x j < m).card
      = ((univ.filter fun j => rank x j < m).image (rank x)).card :=
        (card_image_of_injective _ hinj).symm
    _ = ((univ.image (rank x)).filter fun v => v < m).card := by
        rw [filter_image]
    _ = ((range (n + 1)).filter fun v => v < m).card := by rw [image_rank_eq_range hx]
    _ = (range m).card := by
        congr 1
        ext v
        simp only [mem_filter, mem_range]
        omega
    _ = m := card_range m

/-! ### Step 3: exchangeability and the symmetry argument -/

section Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The score vector `S` is **exchangeable**: its law is invariant under every permutation of
the `n+1` coordinates (implied by i.i.d. sampling of the calibration and test points). -/
def Exchangeable (P : Measure Ω) (S : Ω → Fin (n + 1) → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin (n + 1)), P.map (fun ω i => S ω (σ i)) = P.map S

/-- The rank event `{x | rank x j < m}` as a set of score vectors. -/
def rankSet (m : ℕ) (j : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) := {x | rank x j < m}

lemma rank_eq_sum (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (rank x j : ℝ) = ∑ i, if x i < x j then (1 : ℝ) else 0 := by
  unfold rank
  rw [card_filter]
  push_cast
  rfl

lemma measurableSet_rankSet (m : ℕ) (j : Fin (n + 1)) : MeasurableSet (rankSet m j) := by
  have hmeas : Measurable fun x : Fin (n + 1) → ℝ => ∑ i, if x i < x j then (1 : ℝ) else 0 := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
      measurable_const measurable_const
  have : rankSet m j = {x | (∑ i, if x i < x j then (1 : ℝ) else 0) < (m : ℝ)} := by
    ext x
    simp only [rankSet, Set.mem_setOf_eq, ← rank_eq_sum]
    exact_mod_cast Iff.rfl
  rw [this]
  exact measurableSet_lt hmeas measurable_const

/-- Rank is invariant under relabelling: `rank (x ∘ σ) (σ⁻¹ j) = rank x j`. -/
lemma rank_comp_perm (x : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    rank (fun i => x (σ i)) (σ.symm j) = rank x j := by
  have h1 := rank_eq_sum (fun i => x (σ i)) (σ.symm j)
  have h2 := rank_eq_sum x j
  simp only [Equiv.apply_symm_apply] at h1
  rw [Equiv.sum_comp σ (fun i => if x i < x j then (1 : ℝ) else 0)] at h1
  exact_mod_cast h1.trans h2.symm

/-- Under exchangeability every index has the same probability of rank `< m`. -/
lemma prob_rank_eq (P : Measure Ω) {S : Ω → Fin (n + 1) → ℝ} (hS : Measurable S)
    (hex : Exchangeable P S) (m : ℕ) (j : Fin (n + 1)) :
    P (S ⁻¹' rankSet m j) = P (S ⁻¹' rankSet m (Fin.last n)) := by
  -- the permutation `σ = swap j last` maps index `last` to `j`
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j (Fin.last n)
  have hσ : Measurable fun ω i => S ω (σ i) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply (σ i)).comp hS)
  have hset : S ⁻¹' rankSet m j = (fun ω i => S ω (σ i)) ⁻¹' rankSet m (Fin.last n) := by
    ext ω
    simp only [Set.mem_preimage, rankSet, Set.mem_setOf_eq]
    have hsymm : σ.symm j = Fin.last n := by
      simp [σ, Equiv.swap_apply_left]
    rw [← hsymm, rank_comp_perm]
  rw [hset, ← Measure.map_apply hσ (measurableSet_rankSet m _), hex σ,
    Measure.map_apply hS (measurableSet_rankSet m _)]

/-- **Exact coverage under exchangeability and no ties:**
`P(S_test ≤ qhat) = m / (n+1)`. -/
theorem coverage_eq_of_exchangeable (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → Fin (n + 1) → ℝ} (hS : Measurable S) (hex : Exchangeable P S)
    (hnotie : ∀ᵐ ω ∂P, Function.Injective (S ω)) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    P {ω | S ω (Fin.last n) ≤ conformalQuantile m (S ω)} = (m : ENNReal) / (n + 1) := by
  -- Step 1: the coverage event is the rank event of the test index
  have hevent : {ω | S ω (Fin.last n) ≤ conformalQuantile m (S ω)} =
      S ⁻¹' rankSet m (Fin.last n) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, rankSet]
    exact test_le_quantile_iff_rank_lt hm1 hmn (S ω)
  rw [hevent]
  have hmeasE : ∀ j, MeasurableSet (S ⁻¹' rankSet m j) :=
    fun j => hS (measurableSet_rankSet m j)
  -- Step 2: the indicators of the `n+1` rank events sum to `m` almost surely
  have hsum_ae : (fun ω => ∑ j, (S ⁻¹' rankSet m j).indicator (1 : Ω → ENNReal) ω)
      =ᵐ[P] fun _ => (m : ENNReal) := by
    filter_upwards [hnotie] with ω hω
    have hcard := card_rank_lt_eq (m := m) (by omega) hω
    classical
    simp only [Set.indicator_apply, Set.mem_preimage, rankSet, Set.mem_setOf_eq,
      Pi.one_apply]
    rw [Finset.sum_boole]
    norm_cast
  -- Step 3: integrate
  have htotal : ∑ j, P (S ⁻¹' rankSet m j) = m := by
    calc ∑ j, P (S ⁻¹' rankSet m j)
        = ∑ j, ∫⁻ ω, (S ⁻¹' rankSet m j).indicator 1 ω ∂P := by
          congr 1; ext j; rw [lintegral_indicator_one (hmeasE j)]
      _ = ∫⁻ ω, ∑ j, (S ⁻¹' rankSet m j).indicator 1 ω ∂P := by
          rw [lintegral_finset_sum]
          intro j _
          exact measurable_const.indicator (hmeasE j)
      _ = ∫⁻ _, (m : ENNReal) ∂P := lintegral_congr_ae hsum_ae
      _ = m := by simp
  -- Step 4: all terms are equal (exchangeability)
  have hall : ∑ j, P (S ⁻¹' rankSet m j) = (n + 1) * P (S ⁻¹' rankSet m (Fin.last n)) := by
    rw [Finset.sum_congr rfl (fun j _ => prob_rank_eq P hS hex m j), Finset.sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hall] at htotal
  rw [ENNReal.eq_div_iff (by positivity) (by simp)]
  exact htotal

end Probability

/-! ### Step 4: the bounds `1 - α ≤ m/(n+1) < 1 - α + 1/(n+1)` -/

/-- Arithmetic of the conformal level `m = ⌈(1-α)(n+1)⌉`. -/
theorem coverage_bounds {α : ℝ} (hα0 : α ≤ 1) :
    1 - α ≤ (⌈(1 - α) * (n + 1)⌉₊ : ℝ) / (n + 1) ∧
      (⌈(1 - α) * (n + 1)⌉₊ : ℝ) / (n + 1) < 1 - α + 1 / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hnn : 0 ≤ (1 - α) * (n + 1) := mul_nonneg (by linarith) hn.le
  constructor
  · rw [le_div_iff₀ hn]
    exact Nat.le_ceil _
  · rw [div_lt_iff₀ hn]
    have := Nat.ceil_lt_add_one hnn
    have heq : (1 - α + 1 / (n + 1)) * (n + 1) = (1 - α) * (n + 1) + 1 := by
      field_simp
    rw [heq]
    exact this

/-- Conditions `1 ≤ m ≤ n` on `m = ⌈(1-α)(n+1)⌉` hold when `1/(n+1) ≤ α < 1`. -/
lemma ceil_level_bounds {α : ℝ} (hα1 : α < 1) (hαn : 1 / (n + 1 : ℝ) ≤ α) :
    1 ≤ ⌈(1 - α) * (n + 1)⌉₊ ∧ ⌈(1 - α) * (n + 1)⌉₊ ≤ n := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  constructor
  · rw [Nat.one_le_ceil_iff]
    exact mul_pos (by linarith) hn
  · rw [Nat.ceil_le]
    rw [div_le_iff₀ hn] at hαn
    linarith

/-- **Lemma 4.1 (MVCS finite-sample guarantee).**
Let the `n+1` scores (calibration + test) be exchangeable with almost surely no ties, and let
`1/(n+1) ≤ α < 1`.  With `qhat` the `⌈(1-α)(n+1)⌉`-th smallest calibration score,
`P(S_test ≤ qhat) ∈ [1 - α, 1 - α + 1/(n+1))`. -/
theorem conformal_coverage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Ω → Fin (n + 1) → ℝ} (hS : Measurable S)
    (hex : Exchangeable P S) (hnotie : ∀ᵐ ω ∂P, Function.Injective (S ω))
    {α : ℝ} (hα1 : α < 1) (hαn : 1 / (n + 1 : ℝ) ≤ α) :
    let m := ⌈(1 - α) * (n + 1)⌉₊
    let cov := (P {ω | S ω (Fin.last n) ≤ conformalQuantile m (S ω)}).toReal
    1 - α ≤ cov ∧ cov < 1 - α + 1 / (n + 1) := by
  intro m cov
  obtain ⟨hm1, hmn⟩ := ceil_level_bounds hα1 hαn
  have hcov : cov = (m : ℝ) / (n + 1) := by
    simp only [cov]
    rw [coverage_eq_of_exchangeable P hS hex hnotie hm1 hmn, ENNReal.toReal_div,
      ENNReal.toReal_natCast]
    congr 1
  rw [hcov]
  exact coverage_bounds hα1.le

/-! ### Instantiation with the MVCS nonconformity score -/

/-- Exchangeable data `Z_i = (X_i, Y_i)` and a fixed measurable score `s` (fitted on `D₁`)
yield exchangeable scores `S_i = s(Z_i)`. -/
lemma exchangeable_scores {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) {D : Ω → Fin (n + 1) → Z} (hD : Measurable D)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), P.map (fun ω i => D ω (σ i)) = P.map D)
    {s : Z → ℝ} (hs : Measurable s) :
    Exchangeable P (fun ω i => s (D ω i)) := by
  intro σ
  have hF : Measurable fun z : Fin (n + 1) → Z => fun i => s (z i) :=
    measurable_pi_lambda _ (fun i => hs.comp (measurable_pi_apply i))
  have hDσ : Measurable fun ω i => D ω (σ i) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply (σ i)).comp hD)
  have h1 : (fun ω i => s (D ω (σ i))) = (fun z : Fin (n + 1) → Z => fun i => s (z i)) ∘
      (fun ω i => D ω (σ i)) := rfl
  have h2 : (fun ω i => s (D ω i)) = (fun z : Fin (n + 1) → Z => fun i => s (z i)) ∘ D := rfl
  rw [h1, h2, ← Measure.map_map hF hDσ, ← Measure.map_map hF hD, hex σ]

/-- **Lemma 4.1 for the MVCS score.**  `X_i ∈ ℝᵈ`, `Y_i ∈ ℝᵏ`; after training on `D₁`,
`Mx : ℝᵈ → ℝᵏˣᵏ`, `f : ℝᵈ → ℝᵏ` and the gauge `N` (e.g. `‖·‖_p`) are fixed, and
`s(x, y) = N (M(x) (y - f(x)))`.  The conformal set is
`C(x) = {y | s(x, y) ≤ qhat}` with `qhat` the `⌈(1-α)(n+1)⌉`-th smallest calibration score. -/
theorem mvcs_conformal_coverage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d k : ℕ}
    {X : Ω → Fin (n + 1) → (Fin d → ℝ)} {Y : Ω → Fin (n + 1) → (Fin k → ℝ)}
    (hXY : Measurable fun ω i => (X ω i, Y ω i))
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)),
      P.map (fun ω i => (X ω (σ i), Y ω (σ i))) = P.map fun ω i => (X ω i, Y ω i))
    (Mx : (Fin d → ℝ) → Matrix (Fin k) (Fin k) ℝ) (f : (Fin d → ℝ) → Fin k → ℝ)
    (N : (Fin k → ℝ) → ℝ)
    (hs : Measurable fun z : (Fin d → ℝ) × (Fin k → ℝ) => N (Mx z.1 *ᵥ (z.2 - f z.1)))
    (hnotie : ∀ᵐ ω ∂P, Function.Injective fun i => N (Mx (X ω i) *ᵥ (Y ω i - f (X ω i))))
    {α : ℝ} (hα1 : α < 1) (hαn : 1 / (n + 1 : ℝ) ≤ α) :
    let s : (Fin d → ℝ) → (Fin k → ℝ) → ℝ := fun x y => N (Mx x *ᵥ (y - f x))
    let S : Ω → Fin (n + 1) → ℝ := fun ω i => s (X ω i) (Y ω i)
    let qhat : Ω → ℝ := fun ω => conformalQuantile ⌈(1 - α) * (n + 1)⌉₊ (S ω)
    let cov := (P {ω | s (X ω (Fin.last n)) (Y ω (Fin.last n)) ≤ qhat ω}).toReal
    1 - α ≤ cov ∧ cov < 1 - α + 1 / (n + 1) := by
  intro s S qhat cov
  have hSmeas : Measurable S :=
    measurable_pi_lambda _ (fun i => hs.comp ((measurable_pi_apply i).comp hXY))
  have hSex : Exchangeable P S :=
    exchangeable_scores (Z := (Fin d → ℝ) × (Fin k → ℝ)) P hXY hex hs
  exact conformal_coverage P hSmeas hSex hnotie hα1 hαn

end MVCS
