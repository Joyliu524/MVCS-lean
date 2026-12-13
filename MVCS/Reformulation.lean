import MVCS.OrderStat

/-!
# Proposition 2.1 (Reformulation of the MVCS problem) — corrected and formalised

Paper: S. Braun, L. Aolaritei, M. I. Jordan, F. Bach,
*Minimum Volume Conformal Sets for Multivariate Regression*, JASA (2026),
doi:10.1080/01621459.2026.2692078.

**Original MVCS problem** (eq. (5) of the paper; numbering of arXiv:2503.19068):
```
  minimise   -log det M
  s.t.       M ≻ 0, μ ∈ ℝᵏ,  #{ i | ‖M (yᵢ - μ)‖ ≤ 1 } ≥ n - r + 1.
```
**Reformulated problem** (eq. (6)):
```
  minimise   J(Λ, η) = -log det Λ + σ_r{ ‖Λ yᵢ + η‖ }       over Λ ≻ 0, η ∈ ℝᵏ.
```

The paper states that both problems "have the same optimal value".  The homogeneity argument
in its own proof actually shows (last display of the proof) that the optimal value of (6) is
`k log σ_r + k - k log k` in the scale-optimised form, i.e.

  `inf (6) = inf (5) + (k - k log k)`.

The constant `k - k log k` is nonzero for every integer `k ≥ 1`, so the statement must be read
as "same minimisers / same optimal value up to the explicit constant `k - k log k`".
We formalise the corrected statement:

* `orig_to_reform`  : every feasible `(M, μ)` yields `(Λ, η)` with `J ≤ -log det M + c_k`;
* `reform_to_orig`  : every `(Λ, η)` with `σ_r > 0` yields feasible `(M, μ)` with
                      `-log det M + c_k ≤ J`;
* `orig_unbounded_of_sigma_eq_zero` : the degenerate case `σ_r = 0`;
* `optimal_value_shift` : `∀ t, (∃ feasible, -log det M + c_k < t) ↔ (∃ Λ ≻ 0, J < t)`,
  i.e. the two infima (in `[-∞, ∞)`) differ exactly by `c_k = k - k log k`;
* `minimizer_sigma_eq_k`, `minimizer_recovery` : at a global minimiser of (6) one has
  `σ_r = k`, and `M⋆ = Λ⋆ / σ_r = Λ⋆ / k`, `μ⋆ = -Λ⋆⁻¹ η⋆` solves (5)
  (this is the paper's recovery formula).

**Generality.** The only property of `‖·‖` that is used is *nonnegativity and positive
homogeneity* (`N (c • v) = c * N v` for `c > 0`).  The triangle inequality is never used, so the
result also covers the `ℓ_p` "norms" with `p ∈ (0,1)` that the paper optimises over in
Section 2.2 (Corollary 2.4), although Prop. 2.1 is stated only for norms.
-/

open Matrix Finset

namespace MVCS

variable {k n : ℕ}

/-- A nonnegative, positively homogeneous gauge on `ℝᵏ` (covers every norm and every
`ℓ_p` quasi-norm, `p > 0`). -/
structure PosHomGauge (N : (Fin k → ℝ) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ N v
  smul : ∀ (c : ℝ) (v : Fin k → ℝ), 0 < c → N (c • v) = c * N v

/-- The constant `c_k = k - k log k` by which the two optimal values differ. -/
noncomputable def shiftConst (k : ℕ) : ℝ := k - k * Real.log k

/-- The shift `k - k log k` is **never zero** for `k ≥ 1` (it would force `k = e`).
Together with `optimal_value_shift` this shows that the paper's literal claim
"(5) and (6) have the same optimal value" fails whenever the optimal values are finite. -/
lemma shiftConst_ne_zero (hk : 0 < k) : shiftConst k ≠ 0 := by
  intro h
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmul : (k : ℝ) * (1 - Real.log k) = 0 := by
    rw [mul_sub, mul_one]; exact h
  have hlog : Real.log k = 1 := by
    rcases mul_eq_zero.1 hmul with h1 | h1
    · linarith
    · linarith
  have hexp : (k : ℝ) = Real.exp 1 := by
    rw [← hlog, Real.exp_log hkpos]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [← hexp] at h1 h2
  have h3 : 2 < k := by exact_mod_cast (by linarith : (2 : ℝ) < k)
  have h4 : k < 3 := by exact_mod_cast (by linarith : (k : ℝ) < 3)
  omega

/-- Scores of the reformulated problem: `‖Λ yᵢ + η‖`. -/
def reformScores (N : (Fin k → ℝ) → ℝ) (y : Fin n → Fin k → ℝ)
    (Λ : Matrix (Fin k) (Fin k) ℝ) (η : Fin k → ℝ) : Fin n → ℝ :=
  fun i => N (Λ *ᵥ y i + η)

/-- Objective of the reformulated problem (6): `-log det Λ + σ_r{‖Λ yᵢ + η‖}`. -/
noncomputable def reformObj (r : ℕ) (N : (Fin k → ℝ) → ℝ) (y : Fin n → Fin k → ℝ)
    (Λ : Matrix (Fin k) (Fin k) ℝ) (η : Fin k → ℝ) : ℝ :=
  -Real.log Λ.det + rthLargest r (reformScores N y Λ η)

/-- Feasibility in the original MVCS problem (5). -/
def Feasible (r : ℕ) (N : (Fin k → ℝ) → ℝ) (y : Fin n → Fin k → ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (μ : Fin k → ℝ) : Prop :=
  M.PosDef ∧ n - r + 1 ≤ countLE (fun i => N (M *ᵥ (y i - μ))) 1

/-! ### Elementary scalar facts -/

/-- `-log det (c • Λ) = -log det Λ - k log c` for `c > 0`, `Λ ≻ 0`. -/
lemma neg_log_det_smul {Λ : Matrix (Fin k) (Fin k) ℝ} (hΛ : Λ.PosDef) {c : ℝ} (hc : 0 < c) :
    -Real.log (c • Λ).det = -Real.log Λ.det - k * Real.log c := by
  have hdet : 0 < Λ.det := hΛ.det_pos
  rw [Matrix.det_smul, Fintype.card_fin, Real.log_mul (pow_pos hc k).ne' hdet.ne',
    Real.log_pow]
  ring

lemma reformScores_smul (N : (Fin k → ℝ) → ℝ) (hN : PosHomGauge N) (y : Fin n → Fin k → ℝ)
    (Λ : Matrix (Fin k) (Fin k) ℝ) (η : Fin k → ℝ) {c : ℝ} (hc : 0 < c) :
    reformScores N y (c • Λ) (c • η) = fun i => c * reformScores N y Λ η i := by
  funext i
  simp only [reformScores]
  rw [Matrix.smul_mulVec, ← smul_add, hN.smul c _ hc]

/-- Behaviour of the objective along the ray `ζ ↦ (ζΛ, ζη)`:
`J(ζΛ, ζη) = J(Λ, η) - k log ζ + (ζ - 1) σ_r`. This is the homogeneity argument of the paper. -/
lemma reformObj_smul {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (N : (Fin k → ℝ) → ℝ)
    (hN : PosHomGauge N) (y : Fin n → Fin k → ℝ)
    {Λ : Matrix (Fin k) (Fin k) ℝ} (hΛ : Λ.PosDef) (η : Fin k → ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    reformObj r N y (ζ • Λ) (ζ • η) =
      reformObj r N y Λ η - k * Real.log ζ + (ζ - 1) * rthLargest r (reformScores N y Λ η) := by
  have hrn' : r ≤ Fintype.card (Fin n) := by simpa using hrn
  simp only [reformObj]
  rw [neg_log_det_smul hΛ hζ, reformScores_smul N hN y Λ η hζ,
    rthLargest_smul hr1 hrn' _ hζ]
  ring

/-! ### Direction 1: original problem → reformulation -/

/-- Every feasible `(M, μ)` of the MVCS problem gives `(Λ, η) = (k M, -k M μ)` with
`J(Λ, η) ≤ -log det M + (k - k log k)`. -/
theorem orig_to_reform {r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (N : (Fin k → ℝ) → ℝ) (hN : PosHomGauge N) (y : Fin n → Fin k → ℝ)
    {M : Matrix (Fin k) (Fin k) ℝ} {μ : Fin k → ℝ} (hfeas : Feasible r N y M μ) :
    ∃ Λ η, Λ.PosDef ∧ reformObj r N y Λ η ≤ -Real.log M.det + shiftConst k := by
  obtain ⟨hM, hcount⟩ := hfeas
  have hrn' : r ≤ Fintype.card (Fin n) := by simpa using hrn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(k : ℝ) • M, -(((k : ℝ) • M) *ᵥ μ), hM.smul hkpos, ?_⟩
  -- the scores are `k` times the original scores
  have hscores : reformScores N y ((k : ℝ) • M) (-(((k : ℝ) • M) *ᵥ μ)) =
      fun i => (k : ℝ) * N (M *ᵥ (y i - μ)) := by
    funext i
    simp only [reformScores]
    rw [← sub_eq_add_neg, ← Matrix.mulVec_sub, Matrix.smul_mulVec, hN.smul _ _ hkpos]
  -- feasibility means `σ_r ≤ 1`
  have hσ : rthLargest r (fun i => N (M *ᵥ (y i - μ))) ≤ 1 := by
    rw [rthLargest_le_iff hr1 hrn']
    simpa using hcount
  simp only [reformObj, shiftConst]
  rw [hscores, rthLargest_smul hr1 hrn' _ hkpos, neg_log_det_smul hM hkpos]
  nlinarith

/-! ### Direction 2: reformulation → original problem -/

/-- Every `(Λ, η)` with `s = σ_r{‖Λ yᵢ + η‖} > 0` gives the feasible pair
`M = s⁻¹ Λ`, `μ = -Λ⁻¹ η` with `-log det M + (k - k log k) ≤ J(Λ, η)`.
The inequality is `k log (s/k) ≤ s - k`, i.e. `log x ≤ x - 1`. -/
theorem reform_to_orig {r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (N : (Fin k → ℝ) → ℝ) (hN : PosHomGauge N) (y : Fin n → Fin k → ℝ)
    {Λ : Matrix (Fin k) (Fin k) ℝ} (hΛ : Λ.PosDef) (η : Fin k → ℝ)
    (hs : 0 < rthLargest r (reformScores N y Λ η)) :
    Feasible r N y ((rthLargest r (reformScores N y Λ η))⁻¹ • Λ) (-(Λ⁻¹ *ᵥ η)) ∧
      -Real.log ((rthLargest r (reformScores N y Λ η))⁻¹ • Λ).det + shiftConst k ≤
        reformObj r N y Λ η := by
  set s := rthLargest r (reformScores N y Λ η) with hs_def
  have hrn' : r ≤ Fintype.card (Fin n) := by simpa using hrn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsinv : 0 < s⁻¹ := inv_pos.2 hs
  have hunit : IsUnit Λ.det := isUnit_iff_ne_zero.2 hΛ.det_pos.ne'
  -- `M (yᵢ - μ) = s⁻¹ (Λ yᵢ + η)`
  have hvec : ∀ i, (s⁻¹ • Λ) *ᵥ (y i - -(Λ⁻¹ *ᵥ η)) = s⁻¹ • (Λ *ᵥ y i + η) := by
    intro i
    rw [Matrix.smul_mulVec, sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  refine ⟨⟨hΛ.smul hsinv, ?_⟩, ?_⟩
  · -- feasibility: `#{ s⁻¹ aᵢ ≤ 1 } = #{ aᵢ ≤ s } ≥ n - r + 1`
    have h1 := (rthLargest_le_iff hr1 hrn' (reformScores N y Λ η) s).1 le_rfl
    simp only [Fintype.card_fin] at h1
    have heq : countLE (fun i => N ((s⁻¹ • Λ) *ᵥ (y i - -(Λ⁻¹ *ᵥ η)))) 1 =
        countLE (reformScores N y Λ η) s := by
      unfold countLE
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, reformScores]
      rw [hvec i, hN.smul _ _ hsinv, inv_mul_le_iff₀ hs, mul_one]
    rw [heq]
    exact h1
  · -- objective: `-log det (s⁻¹ Λ) + k - k log k ≤ -log det Λ + s`
    rw [neg_log_det_smul hΛ hsinv]
    simp only [reformObj, shiftConst, ← hs_def]
    have hlog : Real.log (s / k) ≤ s / k - 1 := Real.log_le_sub_one_of_pos (div_pos hs hkpos)
    rw [Real.log_div hs.ne' hkpos.ne'] at hlog
    rw [Real.log_inv]
    have : (k : ℝ) * (Real.log s - Real.log k) ≤ k * (s / k - 1) :=
      mul_le_mul_of_nonneg_left hlog hkpos.le
    have hk' : (k : ℝ) * (s / k - 1) = s - k := by field_simp
    nlinarith

/-! ### Degenerate case `σ_r = 0` -/

/-- If `σ_r{‖Λ yᵢ + η‖} = 0` for some `Λ ≻ 0`, the original problem is unbounded below
(at least `n - r + 1` points coincide, so arbitrarily small sets cover them). -/
theorem orig_unbounded_of_sigma_eq_zero {r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (N : (Fin k → ℝ) → ℝ) (hN : PosHomGauge N) (y : Fin n → Fin k → ℝ)
    {Λ : Matrix (Fin k) (Fin k) ℝ} (hΛ : Λ.PosDef) (η : Fin k → ℝ)
    (hs : rthLargest r (reformScores N y Λ η) = 0) (t : ℝ) :
    ∃ M μ, Feasible r N y M μ ∧ -Real.log M.det ≤ t := by
  have hrn' : r ≤ Fintype.card (Fin n) := by simpa using hrn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hunit : IsUnit Λ.det := isUnit_iff_ne_zero.2 hΛ.det_pos.ne'
  set c := Real.exp ((-Real.log Λ.det - t) / k) with hc_def
  have hc : 0 < c := Real.exp_pos _
  refine ⟨c • Λ, -(Λ⁻¹ *ᵥ η), ⟨hΛ.smul hc, ?_⟩, ?_⟩
  · have h0 := (rthLargest_le_iff hr1 hrn' (reformScores N y Λ η) 0).1 (le_of_eq hs)
    simp only [Fintype.card_fin] at h0
    refine h0.trans (card_le_card ?_)
    intro i hi
    simp only [mem_filter, mem_univ, true_and, reformScores] at hi ⊢
    rw [Matrix.smul_mulVec, sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, hN.smul _ _ hc]
    have h0' : N (Λ *ᵥ y i + η) = 0 := le_antisymm hi (hN.nonneg _)
    rw [h0']
    norm_num
  · rw [neg_log_det_smul hΛ hc, hc_def, Real.log_exp]
    field_simp
    linarith

/-! ### Main theorem: the optimal values differ exactly by `k - k log k` -/

/-- **Proposition 2.1 (corrected).** For every real level `t`,
the original MVCS problem has a feasible point with value `< t - (k - k log k)` iff the
reformulated problem has a point with value `< t`.
Equivalently `inf (6) = inf (5) + (k - k log k)` as elements of `[-∞, ∞)`. -/
theorem optimal_value_shift {r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (N : (Fin k → ℝ) → ℝ) (hN : PosHomGauge N) (y : Fin n → Fin k → ℝ) (t : ℝ) :
    (∃ M μ, Feasible r N y M μ ∧ -Real.log M.det + shiftConst k < t) ↔
      (∃ Λ η, Λ.PosDef ∧ reformObj r N y Λ η < t) := by
  have hrn' : r ≤ Fintype.card (Fin n) := by simpa using hrn
  constructor
  · rintro ⟨M, μ, hfeas, hlt⟩
    obtain ⟨Λ, η, hΛ, hle⟩ := orig_to_reform hk hr1 hrn N hN y hfeas
    exact ⟨Λ, η, hΛ, lt_of_le_of_lt hle hlt⟩
  · rintro ⟨Λ, η, hΛ, hlt⟩
    have hnn : 0 ≤ rthLargest r (reformScores N y Λ η) :=
      rthLargest_nonneg hr1 hrn' (fun i => hN.nonneg _)
    rcases hnn.lt_or_eq with hpos | hzero
    · obtain ⟨hfeas, hle⟩ := reform_to_orig hk hr1 hrn N hN y hΛ η hpos
      exact ⟨_, _, hfeas, lt_of_le_of_lt hle hlt⟩
    · obtain ⟨M, μ, hfeas, hle⟩ :=
        orig_unbounded_of_sigma_eq_zero hk hr1 hrn N hN y hΛ η hzero.symm
          (t - shiftConst k - 1)
      exact ⟨M, μ, hfeas, by linarith⟩

/-! ### Minimisers: `σ_r = k` and the recovery formula -/

/-- A global minimiser of the reformulated objective over `Λ ≻ 0`. -/
def IsReformMinimizer (r : ℕ) (N : (Fin k → ℝ) → ℝ) (y : Fin n → Fin k → ℝ)
    (Λ : Matrix (Fin k) (Fin k) ℝ) (η : Fin k → ℝ) : Prop :=
  Λ.PosDef ∧ ∀ Λ' η', Λ'.PosDef → reformObj r N y Λ η ≤ reformObj r N y Λ' η'

/-- At a global minimiser, `σ_r{‖Λ⋆ yᵢ + η⋆‖} = k` (first-order condition in the scale `ζ`). -/
theorem minimizer_sigma_eq_k {r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (N : (Fin k → ℝ) → ℝ) (hN : PosHomGauge N) (y : Fin n → Fin k → ℝ)
    {Λ : Matrix (Fin k) (Fin k) ℝ} {η : Fin k → ℝ} (hmin : IsReformMinimizer r N y Λ η) :
    rthLargest r (reformScores N y Λ η) = k := by
  obtain ⟨hΛ, hle⟩ := hmin
  have hrn' : r ≤ Fintype.card (Fin n) := by simpa using hrn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set s := rthLargest r (reformScores N y Λ η) with hs_def
  -- optimality along the ray: `0 ≤ -k log ζ + (ζ - 1) s` for all `ζ > 0`
  have hray : ∀ ζ : ℝ, 0 < ζ → 0 ≤ -(k * Real.log ζ) + (ζ - 1) * s := by
    intro ζ hζ
    have h := hle (ζ • Λ) (ζ • η) (hΛ.smul hζ)
    rw [reformObj_smul hr1 hrn N hN y hΛ η hζ] at h
    linarith
  have hnn : 0 ≤ s := rthLargest_nonneg hr1 hrn' (fun i => hN.nonneg _)
  -- `s > 0`: otherwise `ζ = 2` strictly decreases the objective
  have hspos : 0 < s := by
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := hray 2 (by norm_num)
      rw [← h] at h2
      have : 0 < (k : ℝ) * Real.log 2 := mul_pos hkpos (Real.log_pos (by norm_num))
      linarith
  -- take `ζ = k / s`; then `log x ≥ x - 1` for `x = s / k`, forcing `x = 1`
  have h := hray (k / s) (div_pos hkpos hspos)
  have hx : 0 < s / k := div_pos hspos hkpos
  by_contra hne
  have hx1 : s / k ≠ 1 := by
    intro h1; apply hne; field_simp at h1; linarith
  have hlt := Real.log_lt_sub_one_of_pos hx hx1
  have hlog : Real.log (k / s) = -Real.log (s / k) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog] at h
  have h3 : (k / s - 1) * s = k - s := by field_simp
  rw [h3] at h
  have h4 : (k : ℝ) * Real.log (s / k) < k * (s / k - 1) := mul_lt_mul_of_pos_left hlt hkpos
  have h5 : (k : ℝ) * (s / k - 1) = s - k := by field_simp
  linarith

/-- **Recovery formula.** If `(Λ⋆, η⋆)` minimises the reformulated objective, then
`M⋆ = σ_r⁻¹ Λ⋆ = Λ⋆ / k` and `μ⋆ = -Λ⋆⁻¹ η⋆` solve the original MVCS problem. -/
theorem minimizer_recovery {r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (N : (Fin k → ℝ) → ℝ) (hN : PosHomGauge N) (y : Fin n → Fin k → ℝ)
    {Λ : Matrix (Fin k) (Fin k) ℝ} {η : Fin k → ℝ} (hmin : IsReformMinimizer r N y Λ η) :
    Feasible r N y ((k : ℝ)⁻¹ • Λ) (-(Λ⁻¹ *ᵥ η)) ∧
      ∀ M μ, Feasible r N y M μ → -Real.log ((k : ℝ)⁻¹ • Λ).det ≤ -Real.log M.det := by
  have hσ := minimizer_sigma_eq_k hk hr1 hrn N hN y hmin
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < rthLargest r (reformScores N y Λ η) := by rw [hσ]; exact hkpos
  obtain ⟨hfeas, hval⟩ := reform_to_orig hk hr1 hrn N hN y hmin.1 η hpos
  rw [hσ] at hfeas hval
  refine ⟨hfeas, fun M μ hM => ?_⟩
  obtain ⟨Λ', η', hΛ', hle'⟩ := orig_to_reform hk hr1 hrn N hN y hM
  have := hmin.2 Λ' η' hΛ'
  linarith

/-! ### The `k log σ_r` form (eq. (8) of the paper) -/

/-- **Prop. 2.1, `k log σ_r` form.** Under the non-degeneracy assumption `σ_r > 0` for every
`Λ ≻ 0` (e.g. distinct points, `n - r + 1 ≥ 2`, and a definite gauge), the MVCS problem (5) and
`min -log det Λ + k log σ_r{N(Λ yᵢ + η)}` (eq. (8)) have exactly the same optimal value
(no shift).  This is the form used in Cor. 2.4, Prop. 2.6 and Prop. 3.1. -/
theorem optimal_value_log_form {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (N : (Fin k → ℝ) → ℝ) (hN : PosHomGauge N) (y : Fin n → Fin k → ℝ)
    (hσ : ∀ Λ η, Λ.PosDef → 0 < rthLargest r (reformScores N y Λ η)) (t : ℝ) :
    (∃ M μ, Feasible r N y M μ ∧ -Real.log M.det < t) ↔
      (∃ Λ η, Λ.PosDef ∧
        -Real.log Λ.det + k * Real.log (rthLargest r (reformScores N y Λ η)) < t) := by
  have hrn' : r ≤ Fintype.card (Fin n) := by simpa using hrn
  constructor
  · rintro ⟨M, μ, ⟨hM, hcount⟩, hlt⟩
    -- take `Λ = M`, `η = -M μ`: then `σ_r ≤ 1`, so `k log σ_r ≤ 0`
    refine ⟨M, -(M *ᵥ μ), hM, ?_⟩
    have hscores : reformScores N y M (-(M *ᵥ μ)) = fun i => N (M *ᵥ (y i - μ)) := by
      funext i
      simp only [reformScores]
      rw [← sub_eq_add_neg, ← Matrix.mulVec_sub]
    have hpos := hσ M (-(M *ᵥ μ)) hM
    have hle : rthLargest r (reformScores N y M (-(M *ᵥ μ))) ≤ 1 := by
      rw [hscores, rthLargest_le_iff hr1 hrn']
      simpa using hcount
    have hlog : Real.log (rthLargest r (reformScores N y M (-(M *ᵥ μ)))) ≤ 0 :=
      Real.log_nonpos hpos.le hle
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · rintro ⟨Λ, η, hΛ, hlt⟩
    have hs := hσ Λ η hΛ
    set s := rthLargest r (reformScores N y Λ η) with hs_def
    have hunit : IsUnit Λ.det := isUnit_iff_ne_zero.2 hΛ.det_pos.ne'
    have hsinv : 0 < s⁻¹ := inv_pos.2 hs
    refine ⟨s⁻¹ • Λ, -(Λ⁻¹ *ᵥ η), ⟨hΛ.smul hsinv, ?_⟩, ?_⟩
    · have h1 := (rthLargest_le_iff hr1 hrn' (reformScores N y Λ η) s).1 le_rfl
      simp only [Fintype.card_fin] at h1
      have heq : countLE (fun i => N ((s⁻¹ • Λ) *ᵥ (y i - -(Λ⁻¹ *ᵥ η)))) 1 =
          countLE (reformScores N y Λ η) s := by
        unfold countLE
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and, reformScores]
        rw [Matrix.smul_mulVec, sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, hN.smul _ _ hsinv,
          inv_mul_le_iff₀ hs, mul_one]
      rw [heq]; exact h1
    · rw [neg_log_det_smul hΛ hsinv, Real.log_inv]
      linarith

end MVCS
