import FLRW.Analysis.Difference
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrability of the one-dimensional angular-frequency kernel in (2.11), eq:diff. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {ρ : ℝ}

def diffWeight (ρ z : ℝ) := |z| ^ (-1 - 2*ρ)
def diffKernel (ρ a z : ℝ) := diffWeight ρ z * ‖phasor (z*a) - 1‖^2
def diffConst (ρ : ℝ) := ∫ z, diffKernel ρ 1 z

theorem diffWeight_nonneg (ρ z : ℝ) : 0 ≤ diffWeight ρ z := rpow_nonneg (abs_nonneg _) _
theorem diffWeight_eq (ρ z : ℝ) : diffWeight ρ z = (|z| ^ (1+2*ρ))⁻¹ := by
  rw [diffWeight,show -1-2*ρ = -(1+2*ρ) by ring,rpow_neg (abs_nonneg _)]

theorem diffKernel_nonneg (ρ a z : ℝ) : 0 ≤ diffKernel ρ a z :=
  mul_nonneg (diffWeight_nonneg _ _) (sq_nonneg _)

theorem diffWeight_meas (ρ : ℝ) : Measurable (diffWeight ρ) := by
  unfold diffWeight
  fun_prop

theorem diffKernel_meas (ρ a : ℝ) : Measurable (diffKernel ρ a) :=
  (diffWeight_meas ρ).mul ((((phasor_cont.comp
    (continuous_id.mul continuous_const)).sub continuous_const).norm.pow 2).measurable)

theorem diffKernel_tail (ρ a z : ℝ) : ‖diffKernel ρ a z‖ ≤ 4 * diffWeight ρ z := by
  rw [Real.norm_eq_abs,abs_of_nonneg (diffKernel_nonneg _ _ _),diffKernel,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (diffWeight_nonneg _ _)
  have ht := norm_sub_le (phasor (z*a)) (1:ℂ)
  rw [phasor_norm,norm_one] at ht
  nlinarith [norm_nonneg (phasor (z*a) - 1)]

theorem diffKernel_near (ρ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    ‖diffKernel ρ 1 z‖ ≤ |z| ^ (1-2*ρ) := by
  have h := phasor_lipschitz z 0
  rw [show phasor 0 = 1 by simp [phasor],sub_zero] at h
  rw [Real.norm_eq_abs,abs_of_nonneg (diffKernel_nonneg _ _ _),diffKernel,mul_one]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (diffWeight_nonneg _ _)).trans_eq ?_
  rw [diffWeight,← Real.rpow_natCast,← Real.rpow_add (abs_pos.mpr hz)]
  congr 1
  norm_num
  ring

theorem diffKernel_integrable_one (hp : 0 < ρ) (hq : ρ < 1) :
    Integrable (diffKernel ρ 1) := by
  have half {f : ℝ → ℝ} (hm : Measurable f)
      (ha : ∀ z > (0:ℝ), ‖f z‖ ≤ z ^ (1-2*ρ))
      (hb : ∀ z > (0:ℝ), ‖f z‖ ≤ 4 * z ^ (-1-2*ρ)) : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    constructor
    · have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith : -1 < 1-2*ρ)
      exact hi.mono' hm.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun z hz => ha z hz.1)
    have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -1-2*ρ < -1) zero_lt_one
    exact (hi.const_mul 4).mono' hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => hb z (zero_lt_one.trans hz))
  have hr : IntegrableOn (diffKernel ρ 1) (Ioi 0) :=
    half (diffKernel_meas _ _) (fun z hz => by
      simpa only [abs_of_pos hz] using diffKernel_near ρ hz.ne') (fun z hz => by
      simpa only [diffWeight,abs_of_pos hz] using diffKernel_tail ρ 1 z)
  have hl : IntegrableOn (fun z => diffKernel ρ 1 (-z)) (Ioi (-0)) := by
    rw [neg_zero]
    exact half ((diffKernel_meas _ _).comp measurable_neg) (fun z hz => by
      simpa only [abs_neg,abs_of_pos hz] using diffKernel_near ρ (neg_ne_zero.mpr hz.ne'))
      (fun z hz => by simpa only [diffWeight,abs_neg,abs_of_pos hz] using diffKernel_tail ρ 1 (-z))
  have hl' : IntegrableOn (diffKernel ρ 1) (Iio 0) := by simpa only [neg_neg] using hl.comp_neg_Iio
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union,
    integrableOn_Iic_iff_integrableOn_Iio]
  exact ⟨hl',hr⟩

end FLRW
