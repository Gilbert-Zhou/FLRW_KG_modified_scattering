import FLRW.Linear.Frequency
import FLRW.Rescaling

/-! Differentiate the frequency through the dimensionless fraction 1-m²/ω².
This keeps the coefficient bounds uniform for all ξ, including ξ = 0. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t : ℝ}

def frac (t : ℝ) (ξ : Space d) : ℝ := 1 - M.m ^ 2 / M.omega t ξ ^ 2

/-- The logarithmic derivative of the square root of ω. -/
def shift (t : ℝ) (ξ : Space d) : ℝ := -M.α / 2 * (T t)⁻¹ * M.frac t ξ

def shiftD (t : ℝ) (ξ : Space d) : ℝ :=
  (M.α / 2 * M.frac t ξ + M.α^2 * M.frac t ξ * (1 - M.frac t ξ)) * (T t)⁻¹ ^ 2

def omegaD (t : ℝ) (ξ : Space d) : ℝ := 2 * M.shift t ξ * M.omega t ξ
def omegaDD (t : ℝ) (ξ : Space d) : ℝ :=
  (2 * M.shiftD t ξ + 4 * M.shift t ξ ^ 2) * M.omega t ξ

theorem frac_mem (ht : 0 ≤ t) (ξ : Space d) : M.frac t ξ ∈ Icc (0:ℝ) 1 := by
  have hw := M.omega_pos ht ξ
  constructor
  · exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < M.omega t ξ ^ 2)).mpr
      (pow_le_pow_left₀ M.mass.le (M.mass_le_omega ht ξ) _))
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem frac_mul (ht : 0 ≤ t) (ξ : Space d) :
    M.frac t ξ * M.omega t ξ ^ 2 = M.speedSq t * ‖ξ‖^2 := by
  rw [frac, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ (M.omega_pos ht ξ).ne'),
    M.omega_sq ht]
  ring

theorem speedSq_deriv (ht : 0 ≤ t) :
    HasDerivAt M.speedSq (M.speedSq t * ((-2*M.α)/T t)) t :=
  hasDerivAt_weight _ ht

theorem omega_deriv (ht : 0 ≤ t) (ξ : Space d) :
    HasDerivAt (fun y => M.omega y ξ) (M.omegaD t ξ) t := by
  have hw := M.omega_pos ht ξ
  have h0 : M.m^2 + M.speedSq t * ‖ξ‖ ^ 2 ≠ 0 := by rw [← M.omega_sq ht]; positivity
  have hd := (((M.speedSq_deriv ht).mul_const (‖ξ‖^2)).const_add (M.m^2)).sqrt h0
  convert hd using 1 <;> try rfl
  change M.omegaD t ξ = M.speedSq t * (-2*M.α / T t) * ‖ξ‖^2 / (2 * M.omega t ξ)
  have he : M.speedSq t * (-2*M.α / T t) * ‖ξ‖^2 =
      (-2*M.α / T t) * (M.frac t ξ * M.omega t ξ ^ 2) := by
    rw [M.frac_mul ht]; ring
  rw [he, omegaD, shift]
  have ht' := T_pos ht
  field_simp

theorem frac_deriv (ht : 0 ≤ t) (ξ : Space d) :
    HasDerivAt (fun y => M.frac y ξ)
      (4 * M.shift t ξ * (1 - M.frac t ξ)) t := by
  have hw := M.omega_pos ht ξ
  have hd := ((hasDerivAt_const t (M.m^2)).div ((M.omega_deriv ht ξ).pow 2)
    (pow_ne_zero _ hw.ne')).const_sub 1
  convert hd using 1 <;> try rfl
  simp only [Pi.pow_apply,omegaD,frac, Nat.cast_ofNat, pow_one, Nat.reduceSub]
  field_simp
  ring

theorem shift_deriv (ht : 0 ≤ t) (ξ : Space d) :
    HasDerivAt (fun y => M.shift y ξ) (M.shiftD t ξ) t := by
  have hd := (((hasDerivAt_T t).inv (T_pos ht).ne').const_mul (-M.α / 2)).mul
    (M.frac_deriv ht ξ)
  convert hd using 1 <;> try rfl
  simp only [Pi.inv_apply,shift,shiftD]
  ring

theorem omegaD_deriv (ht : 0 ≤ t) (ξ : Space d) :
    HasDerivAt (fun y => M.omegaD y ξ) (M.omegaDD t ξ) t := by
  convert ((M.shift_deriv ht ξ).const_mul 2).mul (M.omega_deriv ht ξ) using 1 <;> try rfl
  simp only [omegaDD,omegaD]
  ring

theorem shift_bound (ht : 0 ≤ t) (ξ : Space d) :
    |M.shift t ξ| ≤ M.α / 2 * (T t)⁻¹ := by
  have h := M.frac_mem ht ξ
  rw [shift,abs_mul,abs_mul,abs_div,abs_neg,abs_of_pos M.α_pos,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (inv_pos.mpr (T_pos ht)),abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (mul_nonneg (half_pos M.α_pos).le
    (inv_pos.mpr (T_pos ht)).le) h.2

theorem shiftD_bound (ht : 0 ≤ t) (ξ : Space d) :
    |M.shiftD t ξ| ≤ (M.α / 2 + M.α ^ 2) * (T t)⁻¹ ^ 2 := by
  obtain ⟨hf,hf'⟩ := M.frac_mem ht ξ
  have ha := M.α_pos
  have hn := sub_nonneg.mpr hf'
  rw [shiftD, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_of_le_one_right (half_pos ha).le hf') ?_) (sq_nonneg _)
  exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ hf)).trans
    (mul_le_of_le_one_right (sq_nonneg _) hf')

end FLRW.Model
