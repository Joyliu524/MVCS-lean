import MVCS.Conformal

/-!
# Extensions of Lemma 4.1

1. `exchangeable_of_iid`: i.i.d. scores are exchangeable, so Lemma 4.1 holds under the paper's
   original i.i.d. assumption (`conformal_coverage_iid`).
2. `coverage_ge_of_exchangeable`: the **lower bound** `P(S_test ≤ q̂) ≥ ⌈(1-α)(n+1)⌉/(n+1)
   ≥ 1 - α` holds **without** the no-ties assumption (the footnote of the paper is only needed
   for the upper bound).
-/

open Finset MeasureTheory ProbabilityTheory

namespace MVCS

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-! ### i.i.d. ⇒ exchangeable -/

/-- If the coordinates of `S` are independent and identically distributed, the law of `S` is
the product measure `ν^{⊗(n+1)}`, which is invariant under permutations of coordinates. -/
theorem exchangeable_of_iid (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → Fin (n + 1) → ℝ} (hS : Measurable S)
    (hind : iIndepFun (fun i ω => S ω i) P)
    (hid : ∀ i, P.map (fun ω => S ω i) = P.map (fun ω => S ω 0)) :
    Exchangeable P S := by
  intro σ
  have hmeas : ∀ i, AEMeasurable (fun ω => S ω i) P :=
    fun i => ((measurable_pi_apply i).comp hS).aemeasurable
  set ν := P.map (fun ω => S ω 0) with hν
  -- the joint law is the product measure
  have hpi : P.map S = Measure.pi (fun _ : Fin (n + 1) => ν) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map hmeas).1 hind
    have h2 : (fun i : Fin (n + 1) => P.map (fun ω => S ω i)) = fun _ => ν := funext hid
    rw [h2] at h1
    exact h1
  have hperm : Measurable fun x : Fin (n + 1) → ℝ => fun i => x (σ i) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (σ i))
  have hcomp : (fun ω i => S ω (σ i)) = (fun x : Fin (n + 1) → ℝ => fun i => x (σ i)) ∘ S :=
    rfl
  rw [hcomp, ← Measure.map_map hperm hS, hpi]
  -- permutation invariance of the product measure
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => ν) σ.symm
  have hfun : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ.symm)) =
      fun x i => x (σ i) := by
    funext x i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + 1) => ℝ)
      σ.symm x (σ i)
    simpa using this
  rw [← hfun]
  exact hmp.map_eq

/-! ### Lower bound without the no-ties assumption -/

/-- For **any** score vector (ties allowed), at least `m` indices have rank `< m`:
all indices with value `≤ q_m` (there are `≥ m` of them) qualify. -/
theorem le_card_rank_lt {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n + 1) (x : Fin (n + 1) → ℝ) :
    m ≤ (univ.filter fun j => rank x j < m).card := by
  have hm' : m ≤ Fintype.card (Fin (n + 1)) := by simpa using hm
  set q := kthSmallest m x
  have h1 : m ≤ countLE x q := le_countLE_kthSmallest hm1 hm' x
  have h2 : countLT x q < m := countLT_kthSmallest_lt hm1 hm' x
  refine h1.trans (card_le_card ?_)
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  -- `rank x j = countLT x (x j) ≤ countLT x q < m`
  have : rank x j = countLT x (x j) := rfl
  rw [this]
  exact lt_of_le_of_lt (countLT_mono x hj) h2

/-- **Lower bound of Lemma 4.1 without the no-ties assumption.** -/
theorem coverage_ge_of_exchangeable (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → Fin (n + 1) → ℝ} (hS : Measurable S) (hex : Exchangeable P S)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (m : ENNReal) / (n + 1) ≤ P {ω | S ω (Fin.last n) ≤ conformalQuantile m (S ω)} := by
  have hevent : {ω | S ω (Fin.last n) ≤ conformalQuantile m (S ω)} =
      S ⁻¹' rankSet m (Fin.last n) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, rankSet]
    exact test_le_quantile_iff_rank_lt hm1 hmn (S ω)
  rw [hevent]
  have hmeasE : ∀ j, MeasurableSet (S ⁻¹' rankSet m j) :=
    fun j => hS (measurableSet_rankSet m j)
  -- pointwise, the indicators sum to at least `m`
  have hsum_ge : ∀ ω, (m : ENNReal) ≤
      ∑ j, (S ⁻¹' rankSet m j).indicator (1 : Ω → ENNReal) ω := by
    intro ω
    have hcard := le_card_rank_lt (m := m) hm1 (by omega) (S ω)
    classical
    simp only [Set.indicator_apply, Set.mem_preimage, rankSet, Set.mem_setOf_eq,
      Pi.one_apply]
    rw [Finset.sum_boole]
    exact_mod_cast hcard
  have htotal : (m : ENNReal) ≤ ∑ j, P (S ⁻¹' rankSet m j) := by
    calc (m : ENNReal) = ∫⁻ _, (m : ENNReal) ∂P := by simp
      _ ≤ ∫⁻ ω, ∑ j, (S ⁻¹' rankSet m j).indicator 1 ω ∂P := lintegral_mono hsum_ge
      _ = ∑ j, ∫⁻ ω, (S ⁻¹' rankSet m j).indicator 1 ω ∂P := by
          rw [lintegral_finset_sum]
          intro j _
          exact measurable_const.indicator (hmeasE j)
      _ = ∑ j, P (S ⁻¹' rankSet m j) := by
          congr 1; ext j; rw [lintegral_indicator_one (hmeasE j)]
  have hall : ∑ j, P (S ⁻¹' rankSet m j) = (n + 1) * P (S ⁻¹' rankSet m (Fin.last n)) := by
    rw [Finset.sum_congr rfl (fun j _ => prob_rank_eq P hS hex m j), Finset.sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hall] at htotal
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm]
  exact htotal

/-- `1 - α ≤ P(S_test ≤ q̂)` for exchangeable scores, **ties allowed**. -/
theorem conformal_coverage_lower (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → Fin (n + 1) → ℝ} (hS : Measurable S) (hex : Exchangeable P S)
    {α : ℝ} (hα1 : α < 1) (hαn : 1 / (n + 1 : ℝ) ≤ α) :
    1 - α ≤ (P {ω | S ω (Fin.last n) ≤
      conformalQuantile ⌈(1 - α) * (n + 1)⌉₊ (S ω)}).toReal := by
  obtain ⟨hm1, hmn⟩ := ceil_level_bounds hα1 hαn
  have hge := coverage_ge_of_exchangeable P hS hex hm1 hmn
  have hreal : ((⌈(1 - α) * (n + 1)⌉₊ : ENNReal) / (n + 1)).toReal =
      (⌈(1 - α) * (n + 1)⌉₊ : ℝ) / (n + 1) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
    congr 1
  have hmono := ENNReal.toReal_mono (measure_ne_top P _) hge
  rw [hreal] at hmono
  exact (coverage_bounds (n := n) hα1.le).1.trans hmono

/-- **Lemma 4.1 under the paper's i.i.d. assumption.** -/
theorem conformal_coverage_iid (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → Fin (n + 1) → ℝ} (hS : Measurable S)
    (hind : iIndepFun (fun i ω => S ω i) P)
    (hid : ∀ i, P.map (fun ω => S ω i) = P.map (fun ω => S ω 0))
    (hnotie : ∀ᵐ ω ∂P, Function.Injective (S ω))
    {α : ℝ} (hα1 : α < 1) (hαn : 1 / (n + 1 : ℝ) ≤ α) :
    let m := ⌈(1 - α) * (n + 1)⌉₊
    let cov := (P {ω | S ω (Fin.last n) ≤ conformalQuantile m (S ω)}).toReal
    1 - α ≤ cov ∧ cov < 1 - α + 1 / (n + 1) :=
  conformal_coverage P hS (exchangeable_of_iid P hS hind hid) hnotie hα1 hαn

end MVCS
