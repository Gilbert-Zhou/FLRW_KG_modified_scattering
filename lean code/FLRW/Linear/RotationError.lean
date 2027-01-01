import FLRW.Linear.ActionMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The action-coordinate error has no frequency loss, prior to comparing the two phases. -/
noncomputable section
open Real Set
namespace FLRW

theorem Plane.rot_diff (θ ψ : ℝ) : ‖rot θ - rot ψ‖ ≤ 2 * |θ - ψ| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have he : (rot θ - rot ψ) x =
      (cos θ - cos ψ) • x + (sin θ - sin ψ) • turn x := by
    simp only [rot,sub_apply,add_apply,smul_apply,ContinuousLinearMap.id_apply,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_turn,Real.norm_eq_abs,Real.norm_eq_abs, two_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (abs_sin_sub_sin_le _ _) (norm_nonneg _))

namespace Model
open Plane Volterra
variable {d : ℕ} (M : Model d) {t : ℝ}

def terminalError := 2 * (M.coeffBound * exp M.coeffBound)
def actionError := M.terminalError + M.shearBound * M.normalBound

theorem terminalError_nonneg : 0 ≤ M.terminalError := by
  have h : 0 ≤ M.coeffBound := M.coeff_controlled.nonneg
  unfold terminalError
  positivity

theorem actionError_pos : 0 < M.actionError :=
  add_pos_of_nonneg_of_pos M.terminalError_nonneg (mul_pos M.shearBound_pos M.normalBound_pos)

theorem normal_error (ht : 0 ≤ t) (ξ : Space d) :
    ‖M.normal t ξ - rot (M.linearPhase t ξ)‖ ≤ M.terminalError * (T t)⁻¹ := by
  have he : M.normal t ξ - rot (M.linearPhase t ξ) =
      (rot (M.linearPhase t ξ)).comp (J M.coeff (t,ξ) - ContinuousLinearMap.id ℝ Plane) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [normal]
  rw [he,terminalError,mul_assoc 2]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_rot _) (M.coeff_controlled.J_error ht ξ) (norm_nonneg _) (by norm_num))

theorem terminal_error (ht : 0 ≤ t) (ξ : Space d) :
    ‖M.terminal t ξ - rot (-M.linearPhase t ξ)‖ ≤ M.terminalError * (T t)⁻¹ := by
  have he : M.terminal t ξ - rot (-M.linearPhase t ξ) =
      (K M.coeff (t,ξ) - ContinuousLinearMap.id ℝ Plane).comp (rot (-M.linearPhase t ξ)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [terminal]
  rw [he,terminalError,mul_assoc 2,mul_comm 2]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (M.coeff_controlled.K_error ht ξ) (norm_rot _) (norm_nonneg _)
      (by have := M.coeff_controlled.nonneg; have := T_pos ht; positivity))

theorem actionForward_error (ht : 0 ≤ t) (ξ : Space d) :
    ‖M.actionForward t ξ - rot (M.linearPhase t ξ)‖ ≤ M.actionError * (T t)⁻¹ := by
  have he : M.actionForward t ξ - rot (M.linearPhase t ξ) =
      M.normal t ξ - rot (M.linearPhase t ξ) -
        (shear (M.correction t ξ)).comp (M.normal t ξ) := by
    rw [M.actionForward_eq ht]
    apply ContinuousLinearMap.ext
    intro x
    simp only [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    abel
  rw [he,actionError,add_mul,mul_right_comm M.shearBound]
  exact (norm_sub_le _ _).trans (add_le_add (M.normal_error ht ξ)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      ((norm_shear _).trans (M.correction_bound ht ξ)) (M.normal_bound ht ξ)
      (norm_nonneg _) (mul_nonneg M.shearBound_pos.le (inv_nonneg.mpr (T_pos ht).le)))))

end Model
end FLRW
