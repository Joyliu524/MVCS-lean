import MVCS.Reformulation

/-!
# The `ℓ_p` gauge for every `p > 0` (Corollary 2.4, fixed `p`)

The paper learns `p ∈ (0, ∞)`; for `p < 1`, `‖v‖_p = (∑ |vᵢ|^p)^{1/p}` is **not** a norm
(no triangle inequality), so Prop. 2.1 — stated for norms — does not literally apply.
Our formal Prop. 2.1 only needs a nonnegative positively homogeneous gauge; here we check that
`‖·‖_p` is such a gauge for every `p > 0`, and obtain Prop. 2.1 for every fixed `p`
(this is Corollary 2.4 before the infimum over `p`, the volume constant `log λ(B_p)` being
independent of `(Λ, η)`).  We also check that every genuine norm is a gauge (non-vacuity).
-/

open Finset

namespace MVCS

variable {k n : ℕ}

/-- `‖v‖_p = (∑ᵢ |vᵢ|^p)^{1/p}`. -/
noncomputable def lpGauge (p : ℝ) (v : Fin k → ℝ) : ℝ := (∑ i, |v i| ^ p) ^ (1 / p)

lemma lpGauge_posHomGauge {p : ℝ} (hp : 0 < p) : PosHomGauge (k := k) (lpGauge p) where
  nonneg v := Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _
  smul c v hc := by
    unfold lpGauge
    have h1 : ∀ i, |(c • v) i| ^ p = c ^ p * |v i| ^ p := by
      intro i
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
        Real.mul_rpow hc.le (abs_nonneg _)]
    simp_rw [h1, ← mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hc.le _)
        (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hc.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Every norm on `ℝᵏ` is a positively homogeneous gauge. -/
lemma norm_posHomGauge : PosHomGauge (k := k) (fun v => ‖v‖) where
  nonneg v := norm_nonneg v
  smul c v hc := by rw [norm_smul, Real.norm_of_nonneg hc.le]

/-- **Prop. 2.1 for the `ℓ_p` gauge, any `p > 0`** (fixed-`p` version of Corollary 2.4). -/
theorem optimal_value_shift_lp {r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {p : ℝ} (hp : 0 < p) (y : Fin n → Fin k → ℝ) (t : ℝ) :
    (∃ M μ, Feasible r (lpGauge p) y M μ ∧ -Real.log M.det + shiftConst k < t) ↔
      (∃ Λ η, Λ.PosDef ∧ reformObj r (lpGauge p) y Λ η < t) :=
  optimal_value_shift hk hr1 hrn (lpGauge p) (lpGauge_posHomGauge hp) y t

/-- Non-degeneracy of the `ℓ_p` scores: `σ_r > 0` for every `p > 0`, `Λ ≻ 0`, `η`. -/
def LpNondegenerate (r : ℕ) (y : Fin n → Fin k → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∀ Λ η, Λ.PosDef → 0 < rthLargest r (reformScores (lpGauge p) y Λ η)

/-- **Corollary 2.4 (Single-norm MVCS), in log-volume form.** Let `logVolBall p = log λ(B_p)`
be the log-volume of the unit `ℓ_p` ball (any function of `p`; its Gamma-function formula is
not needed).  Then minimising the log-volume `-log det M + log λ(B_p)` of the MVCS jointly over
`p > 0, M, μ` has the same optimal value as minimising
`-log det Λ + k log σ_r{‖Λ yᵢ + η‖_p} + log λ(B_p)` over `p > 0, Λ ≻ 0, η` (eq. (14)).
(The paper states the comparison with the *volume* problem (12); the two optimal values agree
after taking `log`.) -/
theorem cor24_single_norm {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (y : Fin n → Fin k → ℝ)
    (logVolBall : ℝ → ℝ) (hnd : LpNondegenerate r y) (t : ℝ) :
    (∃ p, 0 < p ∧ ∃ M μ, Feasible r (lpGauge p) y M μ ∧
        -Real.log M.det + logVolBall p < t) ↔
      (∃ p, 0 < p ∧ ∃ Λ η, Λ.PosDef ∧
        -Real.log Λ.det + k * Real.log (rthLargest r (reformScores (lpGauge p) y Λ η)) +
          logVolBall p < t) := by
  constructor
  · rintro ⟨p, hp, M, μ, hfeas, hlt⟩
    obtain ⟨Λ, η, hΛ, hlt'⟩ := (optimal_value_log_form hr1 hrn (lpGauge p)
      (lpGauge_posHomGauge hp) y (hnd p hp) (t - logVolBall p)).1
        ⟨M, μ, hfeas, by linarith⟩
    exact ⟨p, hp, Λ, η, hΛ, by linarith⟩
  · rintro ⟨p, hp, Λ, η, hΛ, hlt⟩
    obtain ⟨M, μ, hfeas, hlt'⟩ := (optimal_value_log_form hr1 hrn (lpGauge p)
      (lpGauge_posHomGauge hp) y (hnd p hp) (t - logVolBall p)).2
        ⟨Λ, η, hΛ, by linarith⟩
    exact ⟨p, hp, M, μ, hfeas, by linarith⟩

end MVCS
