import FLRW.Slope.Direction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Positive and negative powers on either side of a moving threshold. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {R α β D E : ℝ} {F : ℝ → ℝ}

lemma integrate_small (hr : 0 < R) (ha : 0 < α) (hd : 0 ≤ D)
    (h : ∀ t > 0, t ≤ R → F t ≤ D * t^(α-1)) :
    (∫⁻ t in Ioc 0 R, ENNReal.ofReal (F t)) ≤ ENNReal.ofReal (D * (R^α / α)) := by
  have hp : -1 < α-1 := by linarith
  have ht : IntegrableOn (fun t => t^(α-1)) (Ioc 0 R) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr hp
  have hi := ht.const_mul D
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono
    fun t ht => ENNReal.ofReal_le_ofReal (h t ht.1 ht.2))).trans_eq ?_
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun t => D * t^(α-1) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => mul_nonneg hd (rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
    ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl hp),
    sub_add_cancel,zero_rpow ha.ne',sub_zero]

lemma integrate_large (hr : 0 < R) (hb : 0 < β) (he : 0 ≤ E)
    (h : ∀ t > R, F t ≤ E * t^(-β-1)) :
    (∫⁻ t in Ioi R, ENNReal.ofReal (F t)) ≤ ENNReal.ofReal (E * (R^(-β) / β)) := by
  have hp : -β-1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hp hr).const_mul E
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun t ht => ENNReal.ofReal_le_ofReal (h t ht))).trans_eq ?_
  have hn : 0 ≤ᵐ[volume.restrict (Ioi R)] fun t => E * t^(-β-1) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      mul_nonneg he (rpow_nonneg (hr.trans ht).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
    integral_Ioi_rpow_of_lt hp hr,sub_add_cancel,neg_div_neg_eq]

lemma integrate_even (hm : Measurable F) :
    (∫⁻ z, ENNReal.ofReal (F |z|)) ≤
      (2:ℝ≥0∞) * ∫⁻ t in Ioi 0, ENNReal.ofReal (F t) := by
  let G := fun z => ENNReal.ofReal (F |z|)
  have he : Neg.neg ⁻¹' Ioi (0:ℝ) = Iio 0 := by ext x; simp
  have hh := (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage
    (measurableSet_Ioi (a := (0:ℝ))) (hm.comp (show Measurable (fun z : ℝ => |z|) from continuous_id.abs.measurable)).ennreal_ofReal
  simp only [Function.comp_def,he,abs_neg] at hh
  have h := lintegral_union_le (μ := volume) G (Iic 0) (Ioi 0)
  rw [Iic_union_Ioi,setLIntegral_univ,← setLIntegral_congr Iio_ae_eq_Iic] at h
  unfold G at h
  rw [hh,← two_mul] at h
  refine h.trans (mul_le_mul_right (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi ?_)) _)
  intro t ht
  simp only [abs_of_pos (mem_Ioi.mp ht)]

end FLRW.Slope
