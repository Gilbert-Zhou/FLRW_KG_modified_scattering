import FLRW.Linear.Action

/-! Half a derivative in each physical coordinate, uniformly on finite time intervals. -/
noncomputable section
open Real MeasureTheory
namespace FLRW

variable {d : ℕ}

def energyWeight (ξ : Space d) (z : CPlane) :=
  bracket ξ * ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 / bracket ξ

theorem energyWeight_nonneg (ξ : Space d) (z : CPlane) :
    0 ≤ energyWeight ξ z :=
  add_nonneg (mul_nonneg (bracket_pos ξ).le (sq_nonneg _))
    (div_nonneg (sq_nonneg _) (bracket_pos ξ).le)

def dataDensity (s r : ℝ) (u : Data d) (ξ : Space d) :=
  weight s r ξ ^ 2 * energyWeight ξ (freqPair u ξ)

theorem weight_add_half (s r : ℝ) (ξ : Space d) :
    weight (s+1/2) r ξ ^ 2 = weight s r ξ ^ 2 * bracket ξ := by
  have h := weight_add s r (1/2) 0 ξ
  rw [add_zero] at h
  rw [h,mul_pow,weight_noLog,← sqrt_eq_rpow,Real.sq_sqrt (bracket_pos _).le]

theorem weight_sub_half (s r : ℝ) (ξ : Space d) :
    weight (s-1/2) r ξ ^ 2 = weight s r ξ ^ 2 / bracket ξ := by
  have h := weight_sub s r (1/2) 0 ξ
  rw [sub_zero] at h
  rw [h,div_pow,weight_noLog,← sqrt_eq_rpow,Real.sq_sqrt (bracket_pos _).le]

theorem dataDensity_eq (s r : ℝ) (u : Data d) (ξ : Space d) :
    dataDensity s r u ξ =
    hDensity (s+1/2) r (complexify u.1) ξ + hDensity (s-1/2) r (complexify u.2) ξ := by
  simp only [dataDensity,energyWeight,freqPair,hDensity,weight_add_half,weight_sub_half]
  ring

theorem dataDensity_nonneg (s r : ℝ) (u : Data d) (ξ : Space d) :
    0 ≤ dataDensity s r u ξ := mul_nonneg (sq_nonneg _) (energyWeight_nonneg _ _)

namespace Model
variable (M : Model d) {t R : ℝ}

def floorSpeed (R : ℝ) := min M.m (M.speed R)
def localUpper (R : ℝ) := max (max M.m 1 / M.m) (M.m * M.floorSpeed R)⁻¹
def localLower (R : ℝ) := max (M.m / M.floorSpeed R) M.velocityBound

theorem floorSpeed_pos (hR : 0 ≤ R) : 0 < M.floorSpeed R :=
  lt_min M.mass (M.speed_pos hR)
theorem localUpper_pos (R : ℝ) : 0 < M.localUpper R :=
  lt_of_lt_of_le (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) M.mass)
    (le_max_left _ _)
theorem localLower_pos (R : ℝ) : 0 < M.localLower R :=
  lt_of_lt_of_le M.velocityBound_pos (le_max_right _ _)

theorem cost_local_upper (ht : 0 ≤ t) (hR : t ≤ R) (ξ : Space d) (z : CPlane) :
    M.cost t ξ z ≤ M.localUpper R * energyWeight ξ z := by
  have hm := M.mass
  have hω := M.omega_pos ht ξ
  have hb := bracket_pos ξ
  have hf := M.floorSpeed_pos (ht.trans hR)
  have h1 : M.omega t ξ / M.m ≤ M.localUpper R * bracket ξ := by
    refine (div_le_div_of_nonneg_right (M.omega_le_bracket ht ξ) hm.le).trans ?_
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le
  have h2 : (M.m * M.omega t ξ)⁻¹ ≤ M.localUpper R * (bracket ξ)⁻¹ := by
    calc
      _ ≤ (M.m * (M.floorSpeed R * bracket ξ))⁻¹ :=
        by
          rw [← one_div,← one_div]
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (M.omega_ge_bracket ht hR ξ) hm.le)
      _ = (M.m * M.floorSpeed R)⁻¹ * (bracket ξ)⁻¹ := by rw [← mul_assoc,mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hb.le)
  rw [cost,energyWeight,mul_add,← mul_assoc,div_eq_inv_mul (‖z.2‖ ^ 2),
    div_eq_inv_mul (‖z.2‖ ^ 2),← mul_assoc (M.localUpper R) (bracket ξ)⁻¹]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

theorem cost_local_lower (ht : 0 ≤ t) (hR : t ≤ R) (ξ : Space d) (z : CPlane) :
    energyWeight ξ z ≤ M.localLower R * M.cost t ξ z := by
  have hm := M.mass
  have hω := M.omega_pos ht ξ
  have hb := bracket_pos ξ
  have hf := M.floorSpeed_pos (ht.trans hR)
  have h1 : bracket ξ ≤ M.localLower R * (M.omega t ξ / M.m) := by
    calc
      _ ≤ (M.m / M.floorSpeed R) * (M.omega t ξ / M.m) := by
        rw [show M.m / M.floorSpeed R * (M.omega t ξ / M.m) =
          M.omega t ξ / M.floorSpeed R by field_simp]
        exact (le_div_iff₀' hf).mpr (M.omega_ge_bracket ht hR ξ)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hω.le hm.le)
  have h2 : (bracket ξ)⁻¹ ≤ M.localLower R * (M.m * M.omega t ξ)⁻¹ := by
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ hb (mul_pos hm hω),one_mul]
    calc
      _ ≤ M.m * (max M.m 1 * bracket ξ) := mul_le_mul_of_nonneg_left
        (M.omega_le_bracket ht ξ) hm.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hb.le
  rw [cost,energyWeight,mul_add,← mul_assoc,div_eq_inv_mul (‖z.2‖ ^ 2),
    div_eq_inv_mul (‖z.2‖ ^ 2),← mul_assoc (M.localLower R) (M.m * M.omega t ξ)⁻¹]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

end Model
end FLRW
