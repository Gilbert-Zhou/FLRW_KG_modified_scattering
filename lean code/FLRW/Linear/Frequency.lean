import FLRW.ParameterFacts
import FLRW.Weights
import FLRW.Equation

/-! Exact estimates for the massive frequency, including the zero mode. -/
noncomputable section
open Filter Topology Real Set
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t : ℝ}

def speed (t : ℝ) : ℝ := T t ^ (-M.α)

theorem speed_pos (ht : 0 ≤ t) : 0 < M.speed t := Real.rpow_pos_of_pos (T_pos ht) _

theorem speed_le_one (ht : 0 ≤ t) : M.speed t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_T ht) (neg_nonpos.mpr M.α_pos.le)

theorem speed_anti {u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) : M.speed u ≤ M.speed t :=
  Real.rpow_le_rpow_of_nonpos (T_pos ht) (by unfold T; linarith) (neg_nonpos.mpr M.α_pos.le)

theorem speed_sq (ht : 0 ≤ t) : M.speed t ^ 2 = M.speedSq t := by
  unfold speed speedSq
  rw [← Real.rpow_mul_natCast (T_pos ht).le]
  push_cast
  congr 1
  ring

theorem omega_sq (ht : 0 ≤ t) (ξ : Space d) :
    M.omega t ξ ^ 2 = M.m ^ 2 + M.speedSq t * ‖ξ‖ ^ 2 := by
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg
    (Real.rpow_pos_of_pos (T_pos ht) _).le (sq_nonneg _)))

theorem omega_sq' (ht : 0 ≤ t) (ξ : Space d) :
    M.omega t ξ ^ 2 = M.m ^ 2 + (M.speed t * ‖ξ‖) ^ 2 := by
  rw [M.omega_sq ht,mul_pow,M.speed_sq ht]

theorem omega_nonneg (t : ℝ) (ξ : Space d) : 0 ≤ M.omega t ξ :=
  Real.sqrt_nonneg _

theorem mass_le_omega (ht : 0 ≤ t) (ξ : Space d) : M.m ≤ M.omega t ξ := by
  apply le_of_sq_le_sq _ (M.omega_nonneg _ _)
  rw [M.omega_sq' ht]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem omega_pos (ht : 0 ≤ t) (ξ : Space d) : 0 < M.omega t ξ :=
  M.mass.trans_le (M.mass_le_omega ht ξ)

theorem spatial_le_omega (ht : 0 ≤ t) (ξ : Space d) : M.speed t * ‖ξ‖ ≤ M.omega t ξ := by
  apply le_of_sq_le_sq _ (M.omega_nonneg _ _)
  rw [M.omega_sq' ht]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem omega_le_add (ht : 0 ≤ t) (ξ : Space d) :
    M.omega t ξ ≤ M.m + M.speed t * ‖ξ‖ := by
  have h := mul_nonneg (M.speed_pos ht).le (norm_nonneg ξ)
  apply le_of_sq_le_sq _ (add_nonneg M.mass.le h)
  rw [M.omega_sq' ht]
  nlinarith [mul_nonneg M.mass.le h]

@[simp] theorem omega_zero_mode (t : ℝ) : M.omega t 0 = M.m := by
  simp [omega, Real.sqrt_sq M.mass.le]

@[simp] theorem omega_neg (t : ℝ) (ξ : Space d) : M.omega t (-ξ) = M.omega t ξ := by
  simp [omega]

theorem omega_sub_le (ht : 0 ≤ t) (ξ : Space d) :
    M.omega t ξ - M.m ≤ ‖ξ‖ ^ 2 / (2 * M.m) * M.speedSq t := by
  have hm := M.mass
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [M.omega_sq ht ξ,sq_nonneg (M.omega t ξ - M.m)]

theorem omega_le_bracket (ht : 0 ≤ t) (ξ : Space d) :
    M.omega t ξ ≤ max M.m 1 * bracket ξ := by
  have hm := M.mass
  apply le_of_sq_le_sq _ (mul_nonneg (le_max_of_le_right zero_le_one) (bracket_pos ξ).le)
  rw [M.omega_sq' ht, mul_pow (max M.m 1), bracket_sq, mul_add, mul_one]
  exact add_le_add (pow_le_pow_left₀ hm.le (le_max_left _ _) _)
    (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (M.speed_pos ht).le ((M.speed_le_one ht).trans (le_max_right _ _)) _)
        (sq_nonneg _))

theorem omega_ge_bracket {R : ℝ} (ht : 0 ≤ t) (hR : t ≤ R) (ξ : Space d) :
    min M.m (M.speed R) * bracket ξ ≤ M.omega t ξ := by
  apply le_of_sq_le_sq _ (M.omega_nonneg _ _)
  have hm := (lt_min M.mass (M.speed_pos (ht.trans hR))).le
  rw [M.omega_sq' ht, mul_pow, bracket_sq, mul_add, mul_one]
  exact add_le_add (pow_le_pow_left₀ hm (min_le_left _ _) _)
    (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hm ((min_le_right _ _).trans (M.speed_anti ht hR)) _)
        (sq_nonneg _))

theorem omega_continuousAt (ht : 0 ≤ t) (ξ : Space d) :
    ContinuousAt (fun z : ℝ × Space d => M.omega z.1 z.2) (t,ξ) := by
  have h : ContinuousAt (fun z : ℝ × Space d => T z.1) (t,ξ) :=
    continuousAt_const.add continuousAt_fst
  exact (continuousAt_const.add ((h.rpow_const (Or.inl (T_pos ht).ne')).mul
    (continuousAt_snd.norm.pow 2))).sqrt

theorem omega_continuousAt_time (ht : 0 ≤ t) (ξ : Space d) :
    ContinuousAt (fun y => M.omega y ξ) t :=
  (M.omega_continuousAt ht ξ).comp (f := fun y : ℝ => (y, ξ))
    (continuousAt_id.prodMk_nhds continuousAt_const)

theorem omega_continuous (t : ℝ) : Continuous (M.omega t) :=
  (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt

end FLRW.Model
