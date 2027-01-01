import FLRW.Slope.Estimate

/-! Third differences kill quadratic polynomials at every order 0 < S < 3.
The linear Taylor remainder is used only for 1 < S < 2. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Taylor

def third (t : ℝ) := (phasor t - 1)^3

def firstError (t : ℝ) := phasor t - 1 - (t:ℂ)*Complex.I

lemma third_cont : Continuous third := (phasor_cont.sub continuous_const).pow 3

lemma error_cont : Continuous firstError :=
  (phasor_cont.sub continuous_const).sub (Complex.continuous_ofReal.mul continuous_const)

lemma third_zero : third 0 = 0 := by simp [third,phasor]
lemma error_zero : firstError 0 = 0 := by simp [firstError,phasor]

lemma third_ne_pi : third π ≠ 0 := by
  rw [third,phasor_pi]
  norm_num

lemma third_small (t : ℝ) : ‖third t‖ ≤ |t|^3 := by
  rw [third,norm_pow]
  have h := phasor_lipschitz t 0
  rw [show phasor 0 = 1 by simp [phasor],sub_zero] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma third_large (t : ℝ) : ‖third t‖ ≤ 8 := by
  rw [third,norm_pow]
  have h : ‖phasor t - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_phasor,norm_one];norm_num)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 3).trans (by norm_num)

lemma error_small {t : ℝ} (h : |t| ≤ 1) : ‖firstError t‖ ≤ |t|^2 := by
  have he : ‖(t:ℂ)*Complex.I‖ = |t| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (Complex.norm_exp_sub_one_sub_id_le (he.trans_le h)).trans_eq (congrArg (· ^ 2) he)

lemma error_large (t : ℝ) : ‖firstError t‖ ≤ 2 * |t| := by
  have h := phasor_lipschitz t 0
  rw [show phasor 0 = 1 by simp [phasor],sub_zero] at h
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  linarith

end FLRW.Taylor
