import FLRW.Hardy.Scale

/-! The cost of moving a weighted integral away from its endpoint. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Hardy
variable {H : ℝ → ℝ} {β K : ℝ}

def tailAvg (H : ℝ → ℝ) (a β K x : ℝ) : ℝ :=
  ∫ t in Ioo K (2*K), stretch H a β x t

lemma tail_nn (h : ∀ y, 0 ≤ H y) (a β : ℝ) (hK : 0 < K) (x : ℝ) :
    0 ≤ tailAvg H a β K x :=
  setIntegral_nonneg measurableSet_Ioo
    (fun _ ht => mul_nonneg (rpow_nonneg (hK.trans ht.1).le _) (h _))

lemma stretch_fubini (hm : Measurable H) (hi : Integrable H) (h : ∀ y, 0 ≤ H y)
    (a : ℝ) (hβ : β < 1) (hK : 0 < K) :
    (∀ᵐ x ∂volume, IntegrableOn (stretch H a β x) (Ioo K (2*K))) ∧
      Integrable (tailAvg H a β K) ∧
      (∫ x, tailAvg H a β K x) ≤ K * (K^(β-1) * ∫ y, H y) := by
  have hm' : Measurable (Function.uncurry (stretch H a β)) := by
    unfold Function.uncurry stretch
    fun_prop
  have hc : ContinuousOn (fun t : ℝ => t^(β-1) * ∫ y, H y) (Icc K (2*K)) := by
    intro t ht
    exact ((continuousAt_id.rpow_const (Or.inl (hK.trans_le ht.1).ne')).mul
      continuousAt_const).continuousWithinAt
  have hl := (hc.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hj : Integrable (Function.uncurry (stretch H a β))
      (volume.prod (volume.restrict (Ioo K (2*K)))) := by
    apply (integrable_prod_iff' hm'.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
      stretch_int hi a β (hK.trans ht.1),?_⟩
    refine hl.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := hK.trans ht.1
    have hn (x : ℝ) : 0 ≤ stretch H a β x t :=
      mul_nonneg (rpow_nonneg ht'.le _) (h _)
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact (stretch_eq H a β ht').symm
  refine ⟨hj.prod_right_ae,hj.integral_prod_left,?_⟩
  unfold tailAvg
  rw [integral_integral_swap hj]
  have hc' : Continuous (fun _ : ℝ => K^(β-1) * ∫ y, H y) := continuous_const
  have ht := setIntegral_mono_on hj.integral_prod_right (cint hc') measurableSet_Ioo
    (fun t ht => by
      simp only [Function.uncurry_apply_pair]
      rw [stretch_eq H a β (hK.trans ht.1)]
      exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_nonpos hK ht.1.le (by linarith)) (integral_nonneg h))
  rw [setIntegral_const,volume_real_Ioo,show 2*K-K=K by ring, max_eq_left hK.le,smul_eq_mul] at ht
  exact ht

end FLRW.Hardy
