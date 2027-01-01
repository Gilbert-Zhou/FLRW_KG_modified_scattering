import FLRW.Flow.Resonance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The rank-one part of the real derivative. At zero it is defined by
the same formula and estimated without negative powers of zero. -/
noncomputable section
open Real Filter Topology Set
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {z : ℂ}

def radial (z : ℂ) : ℂ →L[ℝ] ℝ := (M.k * ‖z‖ ^ (M.k-2)) • innerSL ℝ z
def shear (z : ℂ) : ℂ →L[ℝ] ℂ := (M.radial z).smulRight z

theorem radial_apply (z w : ℂ) :
    M.radial z w = M.k * ‖z‖ ^ (M.k-2) * inner ℝ z w := rfl

theorem shear_apply (z w : ℂ) :
    M.shear z w = (M.k * ‖z‖ ^ (M.k-2) * inner ℝ z w) • z := rfl

@[simp] theorem shear_zero : M.shear 0 = 0 := by
  ext w
  simp [shear_apply]

theorem hasFDerivAt_norm_k (hz : z ≠ 0) :
    HasFDerivAt (fun x : ℂ => ‖x‖ ^ M.k) (M.radial z) z := by
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.rpow_const (p := M.k/2)
    (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)))
  have he (x : ℂ) (s : ℝ) : (‖x‖ ^ 2) ^ s = ‖x‖ ^ (2*s) := by
    rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
  simp only [he,show 2*(M.k/2) = M.k by ring,show 2*(M.k/2-1) = M.k-2 by ring] at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro w
  simp only [radial_apply,smul_apply,add_apply,smul_eq_mul,innerSL_apply_apply,
    two_smul]
  ring

theorem shear_estimate (z w : ℂ) :
    ‖M.shear z w‖ ≤ M.k * ‖z‖ ^ M.k * ‖w‖ := by
  by_cases hz : z = 0
  · simp [hz,Real.zero_rpow M.k_pos.ne']
  have hk := M.k_pos
  rw [M.shear_apply,norm_smul,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (mul_nonneg hk.le (rpow_nonneg (norm_nonneg _) _))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm z w) (by positivity)) (norm_nonneg z)).trans_eq ?_
  have he : ‖z‖ ^ (M.k-2) * ‖z‖ ^ 2 = ‖z‖ ^ M.k := by
    rw [← Real.rpow_two,← rpow_add (norm_pos_iff.mpr hz),sub_add_cancel]
  linear_combination (M.k * ‖w‖) * he

theorem shear_norm (z : ℂ) : ‖M.shear z‖ ≤ M.k * ‖z‖ ^ M.k :=
  (M.shear z).opNorm_le_bound (mul_nonneg M.k_pos.le (rpow_nonneg (norm_nonneg _) _))
    (M.shear_estimate z)

theorem shear_cont : Continuous M.shear := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt,M.shear_zero,tendsto_zero_iff_norm_tendsto_zero]
    have h : Continuous (fun x : ℂ => M.k * ‖x‖ ^ M.k) :=
      continuous_const.mul (continuous_id.norm.rpow_const (fun _ => Or.inr M.k_pos.le))
    have h0 := h.tendsto 0
    rw [norm_zero,Real.zero_rpow M.k_pos.ne',mul_zero] at h0
    exact squeeze_zero (fun _ => norm_nonneg _) (M.shear_norm) h0
  have h : ContinuousAt M.radial z :=
    (continuousAt_const.mul (continuousAt_id.norm.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr hz)))).smul (innerSL ℝ).continuous.continuousAt
  exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ).continuous.continuousAt.comp h).clm_apply
    continuousAt_id

end FLRW.Model
