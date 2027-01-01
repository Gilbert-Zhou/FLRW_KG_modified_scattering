import FLRW.Fractional.Kernel

/-! Exact constant of the directional difference integral, including a=0. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {ρ : ℝ}

theorem diffConst_pos (hp : 0 < ρ) (hq : ρ < 1) : 0 < diffConst ρ := by
  have hc : ContinuousAt (diffKernel ρ 1) π := by
    apply ContinuousAt.mul
    · exact continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr pi_pos.ne'))
    exact (((phasor_cont.comp (continuous_id.mul continuous_const)).sub
      continuous_const).norm.pow 2).continuousAt
  have he : 0 < diffKernel ρ 1 π := by
    rw [diffKernel,mul_one,phasor_pi]
    exact mul_pos (rpow_pos_of_pos (abs_pos.mpr pi_pos.ne') _)
      (pow_pos (norm_pos_iff.mpr (by norm_num)) _)
  apply (integral_pos_iff_support_of_nonneg (fun z => diffKernel_nonneg ρ 1 z)
    (diffKernel_integrable_one hp hq)).mpr
  apply Measure.measure_pos_of_mem_nhds volume (x := π)
  exact (hc.eventually (lt_mem_nhds he)).mono fun z hz => ne_of_gt hz

theorem diffKernel_scale (ρ : ℝ) {a : ℝ} (ha : a ≠ 0) (z : ℝ) :
    diffKernel ρ a z = |a|^(1+2*ρ) * diffKernel ρ 1 (z*a) := by
  rw [diffKernel,diffKernel,mul_one,diffWeight_eq,diffWeight_eq,abs_mul,
    mul_rpow (abs_nonneg _) (abs_nonneg _),mul_inv_rev,← mul_assoc,
    ← mul_assoc,mul_inv_cancel₀ (rpow_pos_of_pos (abs_pos.mpr ha) _).ne',one_mul]

theorem diffKernel_zero (ρ : ℝ) : diffKernel ρ 0 = fun _ => 0 := by
  funext z
  simp [diffKernel,phasor]

theorem diffKernel_integrable (hp : 0 < ρ) (hq : ρ < 1) (a : ℝ) :
    Integrable (diffKernel ρ a) := by
  by_cases ha : a = 0
  · rw [ha,diffKernel_zero]
    exact integrable_zero _ _ _
  rw [show diffKernel ρ a = _ from funext (diffKernel_scale ρ ha)]
  exact ((integrable_comp_mul_right_iff _ ha).mpr
    (diffKernel_integrable_one hp hq)).const_mul _

theorem diffKernel_integral (hp : 0 < ρ) (a : ℝ) :
    (∫ z, diffKernel ρ a z) = diffConst ρ * |a|^(2*ρ) := by
  by_cases ha : a = 0
  · rw [ha,diffKernel_zero,integral_zero,abs_zero,zero_rpow (by positivity),mul_zero]
  rw [show diffKernel ρ a = _ from funext (diffKernel_scale ρ ha),
    integral_const_mul,Measure.integral_comp_mul_right,smul_eq_mul,abs_inv,
    rpow_add (abs_pos.mpr ha),rpow_one,diffConst]
  field_simp

end FLRW
