import FLRW.LongRange.Exponents
import FLRW.Linear.Phase

/-! Coercivity of the positive quadratic energy in the rescaled variables. -/
noncomputable section
open Real
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t g : ℝ} {D : Data d}

theorem speedSq_le_one (ht : 0 ≤ t) : M.speedSq t ≤ 1 := by
  rw [← M.speed_sq ht]
  exact pow_le_one₀ (M.speed_pos ht).le (M.speed_le_one ht)

theorem E₀_nonneg (ht : 0 ≤ t) (D : Data d) (g : ℝ) : 0 ≤ M.E₀ t D g := by
  have h := M.speedSq_pos ht
  unfold E₀
  positivity

theorem gradient_energy (_ht : 0 ≤ t) (D : Data d) (g : ℝ) :
    M.speedSq t * g^2 ≤ 2 * M.E₀ t D g := by
  unfold E₀
  linarith [sq_nonneg ‖D.2‖,mul_nonneg (sq_nonneg M.m) (sq_nonneg ‖D.1‖)]

theorem velocity_energy (ht : 0 ≤ t) (D : Data d) (g : ℝ) :
    ‖D.2‖^2 ≤ 2 * M.E₀ t D g := by
  unfold E₀
  linarith [mul_nonneg (M.speedSq_pos ht).le (sq_nonneg g),
    mul_nonneg (sq_nonneg M.m) (sq_nonneg ‖D.1‖)]

theorem mass_energy (ht : 0 ≤ t) (D : Data d) (g : ℝ) :
    M.m^2 * ‖D.1‖^2 ≤ 2 * M.E₀ t D g := by
  unfold E₀
  linarith [sq_nonneg ‖D.2‖,mul_nonneg (M.speedSq_pos ht).le (sq_nonneg g)]

theorem position_energy (ht : 0 ≤ t) (D : Data d) (g : ℝ) :
    ‖D.1‖^2 ≤ (2/M.m^2) * M.E₀ t D g := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos M.mass)]
  exact M.mass_energy ht D g

theorem energy_zero_data (ht : 0 ≤ t) (hz : M.E₀ t D g = 0) : D = 0 := by
  have h1 := M.position_energy ht D g
  have h2 := M.velocity_energy ht D g
  rw [hz,mul_zero] at h1 h2
  exact Prod.ext (norm_eq_zero.mp (by nlinarith : ‖D.1‖ = 0))
    (norm_eq_zero.mp (by nlinarith : ‖D.2‖ = 0))

theorem energy_gradient_bound (ht : 0 ≤ t) (D : Data d) (g : ℝ) :
    ‖D.1‖ + M.speed t * g ≤ (M.m⁻¹+1) * √2 * √(M.E₀ t D g) := by
  have e := M.E₀_nonneg ht D g
  have he : (√2 * √(M.E₀ t D g))^2 = 2 * M.E₀ t D g := by
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sqrt e]
  have h1 : ‖D.1‖ ≤ M.m⁻¹ * (√2 * √(M.E₀ t D g)) := by
    rw [← div_eq_inv_mul,le_div_iff₀' M.mass]
    exact le_of_sq_le_sq (by rw [he,mul_pow]; exact M.mass_energy ht D g) (by positivity)
  have h2 : M.speed t * g ≤ √2 * √(M.E₀ t D g) :=
    le_of_sq_le_sq (by rw [he,mul_pow,M.speed_sq ht]; exact M.gradient_energy ht D g)
      (by positivity)
  exact (add_le_add h1 h2).trans_eq (by ring)

end FLRW.Model
