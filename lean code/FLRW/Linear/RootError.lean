import FLRW.Linear.ErrorScale

/-! Bounds for the factors multiplying the displacement, velocity and source. -/
noncomputable section
open Real
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t : ℝ}

theorem rootProduct_le_omega (ht : 0 ≤ t) (ξ : Space d) :
    M.rootProduct t ξ ≤ M.omega t ξ := by
  calc
    _ ≤ M.rootRatio t ξ * M.rootProduct t ξ :=
      le_mul_of_one_le_left (M.rootProduct_pos ht ξ).le (M.rootRatio_ge_one ht ξ)
    _ = _ := M.root_mul ht ξ

theorem velocityScale_error (ht : 0 ≤ t) (ξ : Space d) :
    |M.rootProduct t ξ - M.m| ≤ (2*M.m)⁻¹ * M.errorScale t ξ ^ 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (M.rootProduct_ge_mass ht ξ))]
  exact (sub_le_sub (M.rootProduct_le_omega ht ξ) le_rfl).trans (M.omega_scale ht ξ)

theorem positionScale_error (ht : 0 ≤ t) (ξ : Space d) :
    |(M.rootRatio t ξ)⁻¹ - 1| ≤ ((2*M.m)⁻¹ / M.m) * M.errorScale t ξ ^ 2 := by
  have hm := M.mass
  have hr := M.rootRatio_pos ht ξ
  have he : |(M.rootRatio t ξ)⁻¹ - 1| =
      |M.rootProduct t ξ - M.m| / M.rootProduct t ξ := by
    conv_rhs => arg 2; rw [← abs_of_pos (M.rootProduct_pos ht ξ)]
    rw [← abs_div,abs_sub_comm]
    congr 1
    rw [rootProduct]
    field_simp
  rw [he,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (M.velocityScale_error ht ξ) hm (M.rootProduct_ge_mass ht ξ)

theorem forceScale_error (ht : 0 ≤ t) (ξ : Space d) :
    |(M.rootProduct t ξ)⁻¹ - M.m⁻¹| ≤ ((2*M.m)⁻¹ / M.m^2) * M.errorScale t ξ ^ 2 := by
  have hm := M.mass
  have hr := M.rootProduct_pos ht ξ
  have he : |(M.rootProduct t ξ)⁻¹ - M.m⁻¹| =
      |M.rootProduct t ξ - M.m| / (M.m * M.rootProduct t ξ) := by
    rw [← abs_of_pos (mul_pos hm hr),← abs_div,abs_sub_comm]
    congr 1
    field_simp
  rw [he,div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) (M.velocityScale_error ht ξ) (pow_pos hm _)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (M.rootProduct_ge_mass ht ξ) hm.le

theorem velocityScale_high (ht : 0 ≤ t) (ξ : Space d) (hh : 1 ≤ M.errorScale t ξ) :
    M.rootProduct t ξ ≤ (M.m + 1) * M.errorScale t ξ ^ (1 / 2 : ℝ) := by
  have hm := M.mass
  have hx := M.errorScale_pos ht ξ
  have hx' := (M.omega_le_add ht ξ).trans
    (add_le_add_right (M.speed_le_scale ht ξ) M.m)
  have hω : M.omega t ξ ≤ (M.m + 1) * M.errorScale t ξ := by
    rw [add_mul,one_mul]
    exact hx'.trans (add_le_add_left (le_mul_of_one_le_right hm.le hh) _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [M.rootProduct_sq ht,mul_pow,← Real.sqrt_eq_rpow,Real.sq_sqrt hx.le, sq, mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hω (M.omega_nonneg _ _) (by positivity)

end FLRW.Model
