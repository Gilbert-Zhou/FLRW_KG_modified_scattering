import FLRW.Linear.Remainder

/-! Positive normalization factors in the two oscillator coordinates. -/
noncomputable section
open Real Set
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t : ℝ}

def rootRatio (t : ℝ) (ξ : Space d) := √(M.omega t ξ / M.m)
def rootProduct (t : ℝ) (ξ : Space d) := M.m * M.rootRatio t ξ

theorem rootRatio_pos (ht : 0 ≤ t) (ξ : Space d) : 0 < M.rootRatio t ξ :=
  sqrt_pos.mpr (div_pos (M.omega_pos ht ξ) M.mass)

theorem rootProduct_pos (ht : 0 ≤ t) (ξ : Space d) : 0 < M.rootProduct t ξ :=
  mul_pos M.mass (M.rootRatio_pos ht ξ)

theorem rootRatio_sq (ht : 0 ≤ t) (ξ : Space d) : M.rootRatio t ξ ^ 2 = M.omega t ξ / M.m :=
  Real.sq_sqrt (div_nonneg (M.omega_pos ht ξ).le M.mass.le)

theorem root_mul (ht : 0 ≤ t) (ξ : Space d) :
    M.rootRatio t ξ * M.rootProduct t ξ = M.omega t ξ := by
  rw [rootProduct,mul_left_comm,← sq,M.rootRatio_sq ht,mul_div_cancel₀ _ M.mass.ne']

theorem rootProduct_sq (ht : 0 ≤ t) (ξ : Space d) : M.rootProduct t ξ ^ 2 = M.m * M.omega t ξ := by
  rw [sq,show M.rootProduct t ξ * M.rootProduct t ξ =
      M.m * (M.rootRatio t ξ * M.rootProduct t ξ) from mul_assoc _ _ _,M.root_mul ht]

theorem rootProduct_eq (ht : 0 ≤ t) (ξ : Space d) :
    M.rootProduct t ξ = √(M.m * M.omega t ξ) := by
  rw [← M.rootProduct_sq ht,sqrt_sq (M.rootProduct_pos ht ξ).le]

theorem rootRatio_ge_one (ht : 0 ≤ t) (ξ : Space d) : 1 ≤ M.rootRatio t ξ := by
  apply le_of_sq_le_sq _ (M.rootRatio_pos ht ξ).le
  rw [one_pow,M.rootRatio_sq ht]
  exact (one_le_div M.mass).mpr (M.mass_le_omega ht ξ)

theorem rootProduct_ge_mass (ht : 0 ≤ t) (ξ : Space d) : M.m ≤ M.rootProduct t ξ :=
  le_mul_of_one_le_right M.mass.le (M.rootRatio_ge_one ht ξ)

theorem rootRatio_inv (ht : 0 ≤ t) (ξ : Space d) :
    (M.rootRatio t ξ)⁻¹ = √(M.m / M.omega t ξ) := by
  rw [rootRatio, ← sqrt_inv, inv_div]

@[simp] theorem rootRatio_neg (t : ℝ) (ξ : Space d) : M.rootRatio t (-ξ) = M.rootRatio t ξ := by
  simp [rootRatio]

@[simp] theorem rootProduct_neg (t : ℝ) (ξ : Space d) : M.rootProduct t (-ξ) = M.rootProduct t ξ := by
  simp [rootProduct]

theorem rootRatio_continuousAt (ht : 0 ≤ t) (ξ : Space d) :
    ContinuousAt (fun z : ℝ × Space d => M.rootRatio z.1 z.2) (t,ξ) :=
  ((M.omega_continuousAt ht ξ).div_const M.m).sqrt

theorem rootProduct_continuousAt (ht : 0 ≤ t) (ξ : Space d) :
    ContinuousAt (fun z : ℝ × Space d => M.rootProduct z.1 z.2) (t,ξ) :=
  continuousAt_const.mul (M.rootRatio_continuousAt ht ξ)

theorem rootRatio_deriv (ht : 0 ≤ t) (ξ : Space d) :
    HasDerivAt (fun y => M.rootRatio y ξ) (M.shift t ξ * M.rootRatio t ξ) t := by
  have h := ((M.omega_deriv ht ξ).div_const M.m).sqrt (div_pos (M.omega_pos ht ξ) M.mass).ne'
  suffices M.omegaD t ξ / M.m / (2*M.rootRatio t ξ) = M.shift t ξ * M.rootRatio t ξ by
    rw [← this]
    exact h
  rw [div_eq_iff (mul_pos (by norm_num : (0:ℝ)<2) (M.rootRatio_pos ht ξ)).ne',
    omegaD,mul_div_assoc,← M.rootRatio_sq ht]
  ring

theorem rootProduct_deriv (ht : 0 ≤ t) (ξ : Space d) :
    HasDerivAt (fun y => M.rootProduct y ξ) (M.shift t ξ * M.rootProduct t ξ) t := by
  unfold rootProduct
  rw [mul_left_comm]
  exact (M.rootRatio_deriv ht ξ).const_mul M.m

end FLRW.Model
