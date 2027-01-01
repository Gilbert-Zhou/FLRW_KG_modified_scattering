import FLRW.Slope.Segment

/-! Pointwise control, including vanishing derivative and equality at the cutoff. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace FLRW.Slope
open Hardy
variable {g f : ℝ → ℝ} {a b x y q β : ℝ}

def density (q β u v : ℝ) := u^(-β) * v^(q+β)

lemma density_nn (q β : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ density q β u v := by unfold density; positivity

lemma density_id {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (q β : ℝ) :
    density q β u v = 2^β * (v^q * (2*u/v)^(-β)) := by
  rw [density,rpow_add hv,div_rpow (by positivity) hv.le,mul_rpow (by positivity) hu.le,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_neg hv.le]
  field_simp

lemma point (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hq : 1 ≤ q) (hβ : 0 ≤ β) (hc : (a,b) ∈ components f) (hx : x ∈ Ioo a b)
    (hJ : IntegrableOn (jump g q β x) (Ioo a b)) :
    density q β |f x| |g x| ≤ 2^β * (|g x|^q * boundary a b x ^ (-β)) +
      2^(q+β) * ∫ t in Ioo a b, jump g q β x t := by
  have hw := boundary_pos hx
  have hj : 0 ≤ ∫ t in Ioo a b, jump g q β x t := integral_nonneg (jump_nn g q β x)
  have hp := zero_lt_one.trans_le hq
  by_cases h : g x = 0
  · rw [density,h,abs_zero,zero_rpow (by positivity : q+β ≠ 0),mul_zero]
    positivity
  have hf := abs_pos.mpr (hc.2.2.2 x hx)
  have hv := abs_pos.mpr h
  let y := x + -2*f x/g x
  have he : (y-x)*g x = -2*f x := by unfold y; rw [add_sub_cancel_left,div_mul_cancel₀ _ h]
  have hy : |y-x| = 2*|f x|/|g x| := by
    unfold y
    rw [add_sub_cancel_left,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hr : 0 < |y-x| := hy.symm ▸ div_pos (mul_pos zero_lt_two hf) hv
  rw [density_id hf hv,← hy]
  rcases lt_or_ge |y-x| (boundary a b x) with ht | ht
  · have hy' : y ∈ Ioo a b := by
      obtain ⟨hl,hu⟩ := lt_min_iff.mp ht
      exact ⟨by linarith [(abs_lt.mp hl).1], by linarith [(abs_lt.mp hu).2]⟩
    have hu := jump_segment hg hq hβ hx hy' hr hJ (remainder hd hg hc hx hy' he)
    rw [div_rpow hv.le (by norm_num),div_le_iff₀ (by positivity : 0 < (2:ℝ)^q)] at hu
    apply le_add_of_nonneg_of_le (by positivity)
    rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_neg hr.le]
    have hh := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 2^β * (|y-x|^β)⁻¹ by positivity)
    have hb := rpow_pos_of_pos hr β
    convert hh using 1 <;> field_simp
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hw ht (neg_nonpos.mpr hβ))
      (by positivity)) (by positivity)) (by positivity)

end FLRW.Slope
