import FLRW.Linear.RotationError

/-! The low/high frequency threshold in (2.5). -/
noncomputable section
open Real
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t : ℝ}

def errorScale (t : ℝ) (ξ : Space d) : ℝ := T t ^ (-M.ν) * bracket ξ

theorem errorScale_pos (ht : 0 ≤ t) (ξ : Space d) : 0 < M.errorScale t ξ :=
  mul_pos (rpow_pos_of_pos (T_pos ht) _) (bracket_pos ξ)

theorem errorScale_sq (ht : 0 ≤ t) (ξ : Space d) :
    M.errorScale t ξ ^ 2 = T t ^ (-2 * M.ν) * bracket ξ ^ 2 := by
  rw [errorScale,mul_pow,← Real.rpow_mul_natCast (T_pos ht).le]
  push_cast
  rw [show -M.ν * 2 = -2 * M.ν by ring]

theorem invT_le_scale_sq (ht : 0 ≤ t) (ξ : Space d) :
    (T t)⁻¹ ≤ M.errorScale t ξ ^ 2 := by
  rw [M.errorScale_sq ht,← Real.rpow_neg_one]
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_T ht) (by linarith [M.ν_le_half] :
    (-1:ℝ) ≤ -2 * M.ν)).trans (le_mul_of_one_le_right (rpow_pos_of_pos (T_pos ht) _).le
      (one_le_pow₀ (one_le_bracket ξ)))

theorem speed_le_scale (ht : 0 ≤ t) (ξ : Space d) :
    M.speed t * ‖ξ‖ ≤ M.errorScale t ξ :=
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_T ht)
    (by linarith [M.ν_le_expansion] : -M.α ≤ -M.ν)) (norm_le_bracket ξ) (norm_nonneg _)
      (rpow_pos_of_pos (T_pos ht) _).le

theorem phase_scale (ht : 0 ≤ t) (ξ : Space d) :
    |M.linearPhase t ξ - M.m*t| ≤ (2 * M.m * M.σ)⁻¹ * M.errorScale t ξ ^ 2 := by
  refine (M.phase_error ht ξ).trans ?_
  rw [← div_eq_inv_mul,M.errorScale_sq ht]
  apply div_le_div_of_nonneg_right _ (mul_pos (mul_pos (by norm_num) M.mass) M.σ_pos).le
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_T ht)
    (by unfold σ; linarith [M.ν_le_expansion])) (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket _) 2)
      (sq_nonneg _) (rpow_pos_of_pos (T_pos ht) _).le

theorem omega_scale (ht : 0 ≤ t) (ξ : Space d) :
    M.omega t ξ - M.m ≤ (2*M.m)⁻¹ * M.errorScale t ξ ^ 2 := by
  refine (M.omega_sub_le ht ξ).trans ?_
  rw [← M.speed_sq ht,div_eq_inv_mul,mul_assoc,mul_comm (‖ξ‖ ^ 2),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (M.speed_pos ht).le (norm_nonneg _)) (M.speed_le_scale ht ξ) _)
    (inv_pos.mpr (mul_pos (by norm_num) M.mass)).le

end FLRW.Model
