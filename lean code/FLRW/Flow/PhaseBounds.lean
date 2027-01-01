import FLRW.Flow.RealDerivative
import FLRW.Analysis.Holder

/-! Pointwise stability of the phase, including the origin. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {x y : ℂ} {L : ℝ}

theorem powerD_norm (z : ℂ) : ‖M.powerD z‖ ≤ M.p * ‖z‖ ^ M.k := by
  rw [powerD]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (M.shear_norm z)).trans_eq ?_)
  rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  generalize ‖z‖ ^ M.k = A
  unfold k
  ring

theorem phaseD_norm (t : ℝ) (z : ℂ) :
    ‖M.phaseD t z‖ ≤ 1 + |M.κ| * M.k * |t| * ‖z‖ ^ M.k := by
  rw [phaseD,norm_smul,phasor_norm,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_id,norm_smul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (M.shear_norm z)
    (by positivity : 0 ≤ |M.κ| * |t|)).trans_eq (by ring))

theorem phase_lipschitz (t : ℝ) (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖phase M.κ M.k t x - phase M.κ M.k t y‖ ≤ (1 + |M.κ| * M.k * |t| * L ^ M.k) * ‖x-y‖ := by
  apply (convex_closedBall (0:ℂ) L).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (M.phase_real_deriv t z).hasFDerivWithinAt) _
    (by simpa [Metric.mem_closedBall] using hy) (by simpa [Metric.mem_closedBall] using hx)
  intro z hz
  have h : ‖z‖ ≤ L := by simpa [Metric.mem_closedBall] using hz
  have hk := M.k_pos
  exact (M.phaseD_norm t z).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h hk.le) (by positivity)))

theorem polarPower_lipschitz (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖M.polarPower x - M.polarPower y‖ ≤ M.p * L ^ M.k * ‖x-y‖ := by
  apply (convex_closedBall (0:ℂ) L).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (M.polarPower_deriv z).hasFDerivWithinAt) _
    (by simpa [Metric.mem_closedBall] using hy) (by simpa [Metric.mem_closedBall] using hx)
  intro z hz
  have h : ‖z‖ ≤ L := by simpa [Metric.mem_closedBall] using hz
  exact (M.powerD_norm z).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) h M.k_pos.le) M.p_pos.le)

theorem phase_step (t r : ℝ) (z : ℂ) :
    ‖phase M.κ M.k t z - phase M.κ M.k r z‖ ≤ |M.κ| * |t-r| * ‖z‖^M.k * ‖z‖ := by
  change ‖z * phasor _ - z * phasor _‖ ≤ _
  rw [← mul_sub,norm_mul,mul_comm ‖z‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (phasor_lipschitz _ _).trans_eq (by
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_neg,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)])

theorem phaseD_eq (t : ℝ) (z w : ℂ) :
    M.phaseD t z w = phasor (-M.κ*t*‖z‖^M.k) *
       (w - Complex.I * ↑(M.κ*M.k*t*‖z‖^(M.k-2)*(star z * w).re) * z) := by
  have hi : inner ℝ z w = (star z * w).re := by
    rw [mul_comm]
    rfl
  simp only [phaseD,smul_apply,add_apply,ContinuousLinearMap.id_apply,smul_eq_mul,shear_apply,
    hi,Complex.real_smul]
  push_cast
  ring

end FLRW.Model
