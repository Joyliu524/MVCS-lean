import MVCS.OrderStat

/-!
# DC decomposition and convex relaxation (Section 2.1 and Appendix A)

`r σ̄_r{aᵢ}` = sum of the `r` largest values.  We define it as a maximum over `r`-subsets,
`topSum r a = max_{|T| = r} ∑_{i ∈ T} aᵢ`, and prove

* `topSum_isLeast` (eq. (26) of the paper):
  `topSum r a = min_ν ∑ᵢ max(aᵢ - ν, 0) + r ν`, the minimum being attained at
  `ν = σ_r{aᵢ}` – the identity behind the convex relaxation (11);
* `rthLargest_eq_topSum_sub` (DC decomposition (9)):
  `σ_r{aᵢ} = r σ̄_r{aᵢ} - (r-1) σ̄_{r-1}{aᵢ}`;
* `convexOn_topSum_comp`: if every `aᵢ(x)` is convex in `x` then `x ↦ topSum r (a x)` is
  convex (convexity of `f` and `g` in the DC decomposition).
-/

open Finset
open scoped Matrix

namespace MVCS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of the `r` largest values, as a maximum over `r`-element subsets
(junk `0` if `r > card ι`). -/
noncomputable def topSum (r : ℕ) (a : ι → ℝ) : ℝ :=
  if h : r ≤ Fintype.card ι then
    ((univ : Finset ι).powersetCard r).sup'
      (powersetCard_nonempty.2 (by simpa using h)) (fun T => ∑ i ∈ T, a i)
  else 0

variable {r : ℕ}

omit [DecidableEq ι] in
lemma le_topSum (a : ι → ℝ) {T : Finset ι} (hT : T.card = r) : ∑ i ∈ T, a i ≤ topSum r a := by
  have h : r ≤ Fintype.card ι := by rw [← hT]; exact card_le_univ T
  simp only [topSum, h, dite_true]
  exact le_sup' (fun T => ∑ i ∈ T, a i) (mem_powersetCard.2 ⟨subset_univ T, hT⟩)

omit [DecidableEq ι] in
lemma exists_topSum_eq (a : ι → ℝ) (h : r ≤ Fintype.card ι) :
    ∃ T : Finset ι, T.card = r ∧ ∑ i ∈ T, a i = topSum r a := by
  simp only [topSum, h, dite_true]
  obtain ⟨T, hT, heq⟩ := exists_mem_eq_sup' (powersetCard_nonempty.2 (by simpa using h))
    (fun T => ∑ i ∈ T, a i)
  exact ⟨T, (mem_powersetCard.1 hT).2, heq.symm⟩

/-- An optimal `r`-subset can be chosen to consist of the `r` largest values:
every element inside is `≥` every element outside (exchange argument). -/
lemma exists_threshold_set (a : ι → ℝ) (h : r ≤ Fintype.card ι) :
    ∃ T : Finset ι, T.card = r ∧ ∑ i ∈ T, a i = topSum r a ∧
      ∀ i ∈ T, ∀ j ∉ T, a j ≤ a i := by
  obtain ⟨T, hTc, hTs⟩ := exists_topSum_eq a h
  refine ⟨T, hTc, hTs, ?_⟩
  intro i hi j hj
  by_contra hlt
  push Not at hlt
  -- swapping `i` for `j` strictly increases the sum
  set T' := insert j (T.erase i)
  have hj' : j ∉ T.erase i := fun hm => hj (mem_of_mem_erase hm)
  have hcard : T'.card = r := by
    rw [card_insert_of_notMem hj', card_erase_of_mem hi, hTc]
    have : 1 ≤ r := by rw [← hTc]; exact card_pos.2 ⟨i, hi⟩
    omega
  have hsum : ∑ l ∈ T', a l = ∑ l ∈ T, a l - a i + a j := by
    rw [sum_insert hj', ← add_sum_erase T a hi]
    ring
  have := le_topSum a hcard
  linarith

omit [DecidableEq ι] in
/-- Upper bound in the variational formula: for every `ν`,
`topSum r a ≤ ∑ᵢ max(aᵢ - ν, 0) + r ν`. -/
lemma topSum_le_relax (a : ι → ℝ) (h : r ≤ Fintype.card ι) (ν : ℝ) :
    topSum r a ≤ ∑ i, max (a i - ν) 0 + r * ν := by
  obtain ⟨T, hTc, hTs⟩ := exists_topSum_eq a h
  rw [← hTs]
  have h1 : ∑ i ∈ T, a i = ∑ i ∈ T, (a i - ν) + r * ν := by
    rw [sum_sub_distrib, sum_const, hTc, nsmul_eq_mul]; ring
  have h2 : ∑ i ∈ T, (a i - ν) ≤ ∑ i ∈ T, max (a i - ν) 0 :=
    sum_le_sum (fun i _ => le_max_left _ _)
  have h3 : ∑ i ∈ T, max (a i - ν) 0 ≤ ∑ i, max (a i - ν) 0 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => le_max_right _ _)
  linarith

/-- The minimum is attained at `ν = min_{i ∈ T} aᵢ` for a threshold set `T`. -/
lemma exists_relax_eq (a : ι → ℝ) (hr1 : 1 ≤ r) (h : r ≤ Fintype.card ι) :
    ∃ ν, ∑ i, max (a i - ν) 0 + r * ν = topSum r a := by
  obtain ⟨T, hTc, hTs, hthr⟩ := exists_threshold_set a h
  have hTne : T.Nonempty := card_pos.1 (by omega)
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image T a hTne
  refine ⟨a i₀, ?_⟩
  -- outside `T` the hinge vanishes, inside it is `aᵢ - ν`
  have hout : ∑ i, max (a i - a i₀) 0 = ∑ i ∈ T, max (a i - a i₀) 0 := by
    symm
    apply sum_subset (subset_univ T)
    intro j _ hj
    have := hthr i₀ hi₀ j hj
    simp [this]
  have hin : ∑ i ∈ T, max (a i - a i₀) 0 = ∑ i ∈ T, (a i - a i₀) := by
    apply sum_congr rfl
    intro i hi
    have := hmin i hi
    exact max_eq_left (by linarith)
  rw [hout, hin, sum_sub_distrib, sum_const, hTc, nsmul_eq_mul, hTs]
  ring

/-- **Variational formula (26).** `topSum r a` is the minimum over `ν ∈ ℝ` of
`∑ᵢ max(aᵢ - ν, 0) + r ν`. -/
theorem topSum_isLeast (a : ι → ℝ) (hr1 : 1 ≤ r) (h : r ≤ Fintype.card ι) :
    IsLeast (Set.range fun ν : ℝ => ∑ i, max (a i - ν) 0 + r * ν) (topSum r a) := by
  obtain ⟨ν, hν⟩ := exists_relax_eq a hr1 h
  refine ⟨⟨ν, hν⟩, ?_⟩
  rintro _ ⟨ν', rfl⟩
  exact topSum_le_relax a h ν'

/-- **DC decomposition.** `σ_r{aᵢ} = r σ̄_r{aᵢ} - (r-1) σ̄_{r-1}{aᵢ}`. -/
theorem rthLargest_eq_topSum_sub (a : ι → ℝ) (hr1 : 1 ≤ r) (h : r ≤ Fintype.card ι) :
    rthLargest r a = topSum r a - topSum (r - 1) a := by
  obtain ⟨T, hTc, hTs, hthr⟩ := exists_threshold_set a h
  have hTne : T.Nonempty := card_pos.1 (by omega)
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image T a hTne
  -- (1) `topSum (r-1) = topSum r - a i₀`
  have hlow : topSum r a - a i₀ ≤ topSum (r - 1) a := by
    have hc : (T.erase i₀).card = r - 1 := by rw [card_erase_of_mem hi₀, hTc]
    have := le_topSum a hc
    rw [← hTs, ← add_sum_erase T a hi₀] at *
    linarith
  have hup : topSum (r - 1) a ≤ topSum r a - a i₀ := by
    obtain ⟨S, hSc, hSs⟩ := exists_topSum_eq a (show r - 1 ≤ Fintype.card ι by omega)
    -- some `j ∈ T` is not in `S` (cardinality)
    have hex : ∃ j ∈ T, j ∉ S := by
      by_contra hcon
      push Not at hcon
      have := card_le_card hcon
      omega
    obtain ⟨j, hjT, hjS⟩ := hex
    have hc : (insert j S).card = r := by rw [card_insert_of_notMem hjS, hSc]; omega
    have h1 := le_topSum a hc
    rw [sum_insert hjS, hSs] at h1
    have h2 := hmin j hjT
    linarith
  -- (2) `a i₀ = σ_r` via the counting characterisation
  have hσ : rthLargest r a = a i₀ := by
    apply le_antisymm
    · rw [rthLargest_le_iff hr1 h]
      -- `(univ \ T) ∪ {i₀}` has `n - r + 1` elements, all `≤ a i₀`
      have hsub : insert i₀ (univ \ T) ⊆ univ.filter fun i => a i ≤ a i₀ := by
        intro i hi
        simp only [mem_insert, mem_sdiff, mem_univ, true_and] at hi
        simp only [mem_filter, mem_univ, true_and]
        rcases hi with rfl | hi
        · exact le_rfl
        · exact hthr i₀ hi₀ i hi
      have hcard : (insert i₀ (univ \ T)).card = Fintype.card ι - r + 1 := by
        rw [card_insert_of_notMem (by simp [hi₀]), card_sdiff_of_subset (subset_univ T), card_univ, hTc]
      unfold countLE
      rw [← hcard]
      exact card_le_card hsub
    · by_contra hlt
      push Not at hlt
      have hcount := (rthLargest_le_iff hr1 h a (rthLargest r a)).1 le_rfl
      -- entries `≤ σ_r < a i₀` lie outside `T`, so there are at most `n - r` of them
      have hsub : (univ.filter fun i => a i ≤ rthLargest r a) ⊆ univ \ T := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        simp only [mem_sdiff, mem_univ, true_and]
        intro hiT
        have := hmin i hiT
        linarith
      have := card_le_card hsub
      rw [card_sdiff_of_subset (subset_univ T), card_univ, hTc] at this
      unfold countLE at hcount
      omega
  rw [hσ]
  linarith

omit [DecidableEq ι] in
/-- **Convexity of `r σ̄_r` along convex scores.** If each `x ↦ aᵢ(x)` is convex on `s`,
then `x ↦ topSum r (a x)` is convex on `s` (maximum of convex functions).
With `aᵢ(Λ, η) = ‖Λ yᵢ + η‖` this gives the convexity of `f` and `g` in the
DC decomposition. -/
theorem convexOn_topSum_comp {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (a : E → ι → ℝ) (ha : ∀ i, ConvexOn ℝ s fun x => a x i)
    (h : r ≤ Fintype.card ι) : ConvexOn ℝ s fun x => topSum r (a x) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy u v hu hv huv
  show topSum r (a (u • x + v • y)) ≤ u • topSum r (a x) + v • topSum r (a y)
  obtain ⟨T, hTc, hTs⟩ := exists_topSum_eq (a (u • x + v • y)) h
  rw [← hTs]
  calc ∑ i ∈ T, a (u • x + v • y) i
      ≤ ∑ i ∈ T, (u • a x i + v • a y i) :=
        sum_le_sum (fun i _ => (ha i).2 hx hy hu hv huv)
    _ = u * ∑ i ∈ T, a x i + v * ∑ i ∈ T, a y i := by
        simp only [smul_eq_mul]; rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ u * topSum r (a x) + v * topSum r (a y) := by
        gcongr
        · exact le_topSum _ hTc
        · exact le_topSum _ hTc
    _ = u • topSum r (a x) + v • topSum r (a y) := by simp only [smul_eq_mul]

/-- For any convex gauge `N` (e.g. any norm), the score `(Λ, η) ↦ N(Λ y + η)` is jointly convex
(composition of a convex function with an affine map). -/
lemma convexOn_score {k : ℕ} (N : (Fin k → ℝ) → ℝ) (hN : ConvexOn ℝ Set.univ N)
    (y : Fin k → ℝ) :
    ConvexOn ℝ Set.univ fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => N (p.1 *ᵥ y + p.2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ u v hu hv huv
  show N ((u • x + v • z).1 *ᵥ y + (u • x + v • z).2) ≤
    u • N (x.1 *ᵥ y + x.2) + v • N (z.1 *ᵥ y + z.2)
  have hlin : (u • x + v • z).1 *ᵥ y + (u • x + v • z).2 =
      u • (x.1 *ᵥ y + x.2) + v • (z.1 *ᵥ y + z.2) := by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Matrix.add_mulVec,
      Matrix.smul_mulVec, smul_add]
    abel
  rw [hlin]
  exact hN.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv

/-- **Convexity of the DC components (non-`log det` part).** For a convex gauge `N`,
`(Λ, η) ↦ r σ̄_r{N(Λ yᵢ + η)} = topSum r (…)` is jointly convex.  With `r` this is the second
summand of `f`, with `r - 1` it is `g` in the DC decomposition (9). -/
theorem convexOn_topSum_scores {k n r : ℕ} (N : (Fin k → ℝ) → ℝ) (hN : ConvexOn ℝ Set.univ N)
    (y : Fin n → Fin k → ℝ) (hr : r ≤ n) :
    ConvexOn ℝ Set.univ fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) =>
      topSum r (fun i => N (p.1 *ᵥ y i + p.2)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx z hz u v hu hv huv
  have hr' : r ≤ Fintype.card (Fin n) := by simpa using hr
  set w := u • x + v • z
  show topSum r (fun i => N (w.1 *ᵥ y i + w.2)) ≤
    u • topSum r (fun i => N (x.1 *ᵥ y i + x.2)) + v • topSum r (fun i => N (z.1 *ᵥ y i + z.2))
  obtain ⟨T, hTc, hTs⟩ := exists_topSum_eq (fun i => N (w.1 *ᵥ y i + w.2)) hr'
  rw [← hTs]
  calc ∑ i ∈ T, N (w.1 *ᵥ y i + w.2)
      ≤ ∑ i ∈ T, (u • N (x.1 *ᵥ y i + x.2) + v • N (z.1 *ᵥ y i + z.2)) :=
        sum_le_sum (fun i _ => (convexOn_score N hN (y i)).2 hx hz hu hv huv)
    _ = u * ∑ i ∈ T, N (x.1 *ᵥ y i + x.2) + v * ∑ i ∈ T, N (z.1 *ᵥ y i + z.2) := by
        simp only [smul_eq_mul]; rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ u * topSum r (fun i => N (x.1 *ᵥ y i + x.2)) +
          v * topSum r (fun i => N (z.1 *ᵥ y i + z.2)) := by
        gcongr
        · exact le_topSum _ hTc
        · exact le_topSum _ hTc
    _ = _ := by simp only [smul_eq_mul]

/-- Every norm is a convex gauge, so `convexOn_topSum_scores` applies to the paper's norms. -/
lemma convexOn_norm_fun {k : ℕ} : ConvexOn ℝ Set.univ fun v : Fin k → ℝ => ‖v‖ :=
  convexOn_univ_norm

end MVCS
