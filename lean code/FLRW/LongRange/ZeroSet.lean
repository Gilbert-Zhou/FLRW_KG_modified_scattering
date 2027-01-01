import FLRW.LongRange.AC

/-! Propagation of a zero by comparison on small-energy intervals and connectedness. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace FLRW

variable {e p f g : ℝ → ℝ} {K x y : ℝ}

theorem compare_zero_segment
    (hf : ACForward f) (he : ∀ t ≥ (0:ℝ), 0 ≤ e t)
    (hc : ∀ t ≥ (0:ℝ), p t ≤ 1/2 → e t / 2 ≤ f t ∧ f t ≤ 3 * e t / 2)
    (hd : ∀ᵐ t : ℝ, 0 < t → p t ≤ 1/2 → HasDerivAt f (g t) t ∧ |g t| ≤ K * f t)
    (hx : 0 ≤ x) (hxy : x ≤ y) (h : ∀ t ∈ Icc x y, p t ≤ 1/2) :
    e x = 0 ↔ e y = 0 := by
  have hy := hx.trans hxy
  obtain ⟨h1,h2⟩ := ac_two_sided (g := g) (K := K) hf hx hxy (by
    filter_upwards [hd] with t ht ht'
    exact ht (hx.trans_lt ht'.1) (h t (Ioc_subset_Icc_self ht')))
  obtain ⟨hx₁,hx₂⟩ := hc x hx (h x ⟨le_rfl,hxy⟩)
  obtain ⟨hy₁,hy₂⟩ := hc y hy (h y ⟨hxy,le_rfl⟩)
  constructor
  · intro hz
    apply le_antisymm _ (he y hy)
    have hfy : f y ≤ 0 := nonpos_of_mul_nonpos_right
      (h2.trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith))) (exp_pos _)
    linarith
  · intro hz
    apply le_antisymm _ (he x hx)
    have hfx : f x ≤ 0 := nonpos_of_mul_nonpos_right
      (h1.trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith))) (exp_pos _)
    linarith

theorem energy_zero_propagation
    (he : ∀ t ≥ (0:ℝ), 0 ≤ e t) (hec : ContinuousOn e forwardTime)
    (hp : ContinuousOn p forwardTime) (hp0 : ∀ t ≥ (0:ℝ), e t = 0 → p t = 0)
    (hf : ACForward f)
    (hc : ∀ t ≥ (0:ℝ), p t ≤ 1/2 → e t / 2 ≤ f t ∧ f t ≤ 3 * e t / 2)
    (hd : ∀ᵐ t : ℝ, 0 < t → p t ≤ 1/2 → HasDerivAt f (g t) t ∧ |g t| ≤ K * f t)
    (hx : 0 ≤ x) (hz : e x = 0) : ∀ t ≥ (0:ℝ), e t = 0 := by
  let Z : Set forwardTime := {z | e z = 0}
  have hcl : IsClosed Z :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hec) continuous_const
  have hop : IsOpen Z := by
    apply Metric.isOpen_iff.mpr
    intro z hZ
    have hsmall : {t | p t < 1/2} ∈ 𝓝[forwardTime] (z:ℝ) :=
      (hp z z.property).eventually (gt_mem_nhds (by rw [hp0 z z.property hZ]; norm_num))
    obtain ⟨ε,hε,h⟩ := Metric.mem_nhdsWithin_iff.mp hsmall
    refine ⟨ε,hε,?_⟩
    intro y hy
    have hdist : |(y:ℝ) - (z:ℝ)| < ε := by
      rw [← Real.dist_eq]
      exact hy
    rcases le_total (z:ℝ) (y:ℝ) with hzy | hyz
    · refine (compare_zero_segment hf he hc hd z.property hzy ?_).mp hZ
      intro t ht
      apply le_of_lt
      apply h
      refine ⟨?_,z.property.trans ht.1⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [ht.1,ht.2,(abs_lt.mp hdist).2]
    · refine (compare_zero_segment hf he hc hd y.property hyz ?_).mpr hZ
      intro t ht
      apply le_of_lt
      apply h
      refine ⟨?_,y.property.trans ht.1⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [ht.1,ht.2,(abs_lt.mp hdist).1]
  let : PreconnectedSpace forwardTime :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have hu : Z = univ := (show IsClopen Z from ⟨hcl,hop⟩).eq_univ ⟨⟨x,hx⟩,hz⟩
  exact fun t ht => show (⟨t,ht⟩ : forwardTime) ∈ Z by rw [hu]; exact mem_univ _

end FLRW
