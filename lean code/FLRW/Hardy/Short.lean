import FLRW.Hardy.Fubini

/-! Pointwise estimate for short distances to the left endpoint. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Hardy
variable {g H : ℝ → ℝ} {a b x t q β K : ℝ}

lemma pow_triangle {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : A ≤ B+C) (hq : 0 ≤ q) : A^q ≤ 2^q * (B^q+C^q) := by
  have ht : A ≤ 2 * max B C := by linarith [le_max_left B C, le_max_right B C]
  refine (rpow_le_rpow hA ht hq).trans ?_
  rw [mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total B C with h' | h'
  · rw [max_eq_right h']; exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h']; exact le_add_of_nonneg_right (by positivity)

lemma short_point (g : ℝ → ℝ) (hq : 0 < q) (hβ : 0 ≤ β) (hK : 1 ≤ K)
    (hx : a < x) (hs : 2*K*(x-a) ≤ b-a) (ht : t ∈ Ioo K (2*K)) :
    weight g q β a x ≤ 2^q * ((2*K)^(1+β) * ((x-a) *
      (Ioo a b).indicator (jump g q β x) (a+(x-a)*t)) +
      stretch (left g q β a b) a β x t) := by
  let y := a+(x-a)*t
  have hr := sub_pos.mpr hx
  have hk := zero_lt_one.trans_le hK
  have ht' := hk.trans ht.1
  have hy : y ∈ Ioo a b := by
    unfold y
    exact ⟨lt_add_of_pos_right _ (by positivity),by nlinarith [mul_lt_mul_of_pos_left ht.2 hr]⟩
  have hd : |x-y| ≤ 2*K*(x-a) := by
    unfold y
    rw [abs_le]
    constructor <;> nlinarith [mul_lt_mul_of_pos_left ht.2 hr,mul_lt_mul_of_pos_left
      (hK.trans_lt ht.1) hr]
  have hc := (pow_triangle (abs_nonneg (g x)) (abs_nonneg (g x - g y)) (abs_nonneg (g y))
    (by simpa using abs_add_le (g x-g y) (g y)) hq.le).trans
      (mul_le_mul_of_nonneg_left (add_le_add (jump_bound g hq hβ (by positivity) hd) le_rfl) (by positivity))
  change weight g q β a x ≤ 2^q * ((2*K)^(1+β) * ((x-a) *
    (Ioo a b).indicator (jump g q β x) y) + t^β * left g q β a b y)
  rw [indicator_of_mem hy, left, indicator_of_mem hy, weight, weight, show y-a=(x-a)*t by unfold y; ring,
    mul_rpow hr.le ht'.le, rpow_neg ht'.le]
  rw [mul_rpow (by positivity : 0 ≤ 2*K) hr.le, rpow_add hr, rpow_one] at hc
  rw [rpow_neg hr.le]
  have hu := rpow_pos_of_pos hr β
  have hv := rpow_pos_of_pos ht' β
  convert mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hu.le) using 1
  field_simp
  <;> ring

end FLRW.Hardy
