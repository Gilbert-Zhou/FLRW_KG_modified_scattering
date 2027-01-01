import FLRW.Analysis.ScaledEmbedding
import FLRW.Analysis.HBound
import FLRW.Analysis.Multiplier

/-! Comparison of weights with arbitrary real logarithmic correction. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {j n : ℕ}

lemma freq_one (j : ℕ) : 1 ≤ freq j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
lemma freq_mono : Monotone freq := fun _ _ h => pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
lemma freq_mul (j n : ℕ) : freq (j+n) = freq j * freq n := pow_add _ _ _
lemma freq_quot (h : j ≤ n) : freq n / freq j = freq (n-j) := by
  rw [div_eq_iff (freq_pos j).ne',← freq_mul,Nat.sub_add_cancel h]

lemma logScale_pos (j : ℕ) : 0 < logScale j :=
  add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg (freq_one _))

lemma bandWeight_pos (s r : ℝ) (j : ℕ) : 0 < bandWeight s r j :=
  mul_pos (rpow_pos_of_pos (freq_pos _) _) (rpow_pos_of_pos (logScale_pos _) _)

namespace Dyadic
variable {s r a b x y : ℝ}

def W (s r x : ℝ) := x^s * (1+log x)^r
lemma W_pos (hx : 1 ≤ x) (s r : ℝ) : 0 < W s r x :=
  mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
    (rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hx)) _)

lemma W_neg (hx : 1 ≤ x) (s r : ℝ) : W (-s) (-r) x = (W s r x)⁻¹ := by
  rw [W,W,rpow_neg (zero_le_one.trans hx),
    rpow_neg (add_nonneg zero_le_one (log_nonneg hx)),mul_inv]

lemma log_ratio (hx : 1 ≤ x) (hy : x ≤ y) (r : ℝ) :
    (1+log y)^r / (1+log x)^r ≤ (1+log (y/x))^(max r 0) := by
  have hx0 := zero_lt_one.trans_le hx
  have hy0 := hx0.trans_le hy
  have h1 := log_nonneg hx
  have h2 := log_nonneg (hx.trans hy)
  have h3 := log_nonneg ((one_le_div hx0).mpr hy)
  rw [← div_rpow (by positivity) (by positivity)]
  have h4 : 1 ≤ (1+log y)/(1+log x) := (one_le_div (by positivity)).mpr
    (add_le_add le_rfl (log_le_log hx0 hy))
  have h5 : (1+log y)/(1+log x) ≤ 1+log (y/x) := by
    rw [div_le_iff₀ (by positivity : 0 < 1+log x)]
    have h6 := mul_nonneg h3 h1
    rw [log_div hy0.ne' hx0.ne'] at h6 ⊢
    linarith
  exact (rpow_le_rpow_of_exponent_le h4 (le_max_left r 0)).trans
    (rpow_le_rpow (by positivity) h5 (le_max_right _ _))

end Dyadic
end FLRW
