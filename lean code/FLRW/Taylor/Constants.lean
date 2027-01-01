import FLRW.Taylor.Moment

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Taylor
variable {m : ℝ → ℂ} {S a : ℝ}

lemma third_int (hs : 0 < S) (ht : S < 3) : Integrable (kernel third S 1) := by
  apply kernel_int (C := 8) third_cont hs ht hs
  · intro z _
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
    exact (third_small _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  intro z _
  rw [rpow_zero,mul_one]
  exact third_large _

lemma error_int (hs : 1 < S) (ht : S < 2) : Integrable (kernel firstError S 1) := by
  apply kernel_int (C := 2) error_cont (zero_lt_one.trans hs) ht hs
  · intro z hz
    rw [rpow_two]
    exact (error_small hz).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  intro z _
  rw [rpow_one]
  exact error_large _

lemma moment_nn (m : ℝ → ℂ) (S : ℝ) : 0 ≤ moment m S := integral_nonneg (kernel_nn m S 1)

lemma third_pos (hs : 0 < S) (ht : S < 3) : 0 < moment third S := by
  have hc : ContinuousAt (kernel third S 1) π := by
    apply ContinuousAt.mul
    · exact continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr pi_pos.ne'))
    exact ((third_cont.comp (continuous_id.mul continuous_const)).norm.pow 2).continuousAt
  have he : 0 < kernel third S 1 π := by
    rw [kernel,mul_one,diffWeight]
    exact mul_pos (rpow_pos_of_pos (abs_pos.mpr pi_pos.ne') _)
      (pow_pos (norm_pos_iff.mpr third_ne_pi) _)
  apply (integral_pos_iff_support_of_nonneg (kernel_nn third S 1) (third_int hs ht)).mpr
  exact Measure.measure_pos_of_mem_nhds volume
    ((hc.eventually (lt_mem_nhds he)).mono fun z hz => ne_of_gt hz)

lemma scale (m : ℝ → ℂ) (S : ℝ) (ha : a ≠ 0) (z : ℝ) :
    kernel m S a z = |a|^(1+2*S) * kernel m S 1 (z*a) := by
  rw [kernel,kernel,mul_one,diffWeight_eq,diffWeight_eq,abs_mul,
    mul_rpow (abs_nonneg _) (abs_nonneg _),mul_inv_rev,← mul_assoc,
    ← mul_assoc,mul_inv_cancel₀ (rpow_pos_of_pos (abs_pos.mpr ha) _).ne',one_mul]

lemma section_integral (hs : 0 < S) (hm : m 0 = 0) (hi : Integrable (kernel m S 1)) (a : ℝ) :
    Integrable (kernel m S a) ∧
      (∫ z, kernel m S a z) = moment m S * |a|^(2*S) := by
  by_cases ha : a = 0
  · subst a
    have he : kernel m S 0 = fun _ => 0 := by funext z; simp [kernel,hm]
    rw [he,integral_zero,abs_zero,zero_rpow (by positivity),mul_zero]
    exact ⟨integrable_zero _ _ _,rfl⟩
  rw [show kernel m S a = _ from funext (scale m S ha)]
  refine ⟨((integrable_comp_mul_right_iff _ ha).mpr hi).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_right,smul_eq_mul,abs_inv,
    rpow_add (abs_pos.mpr ha),rpow_one,moment]
  field_simp

end FLRW.Taylor
