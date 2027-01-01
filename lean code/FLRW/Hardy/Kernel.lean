import FLRW.Hardy.Mean

/-! Fractional Gagliardo kernel and control on subintervals. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Hardy
variable {g : ℝ → ℝ} {a b q β x y L : ℝ}

def jump (g : ℝ → ℝ) (q β x y : ℝ) : ℝ :=
  |g x - g y| ^ q / |x-y| ^ (1+β)

lemma jump_nn (g : ℝ → ℝ) (q β x y : ℝ) : 0 ≤ jump g q β x y := by
  unfold jump
  positivity

lemma jump_meas (hg : Measurable g) (q β : ℝ) :
    Measurable (Function.uncurry (jump g q β)) := by
  unfold Function.uncurry jump
  fun_prop

lemma jump_bound (g : ℝ → ℝ) (hq : 0 < q) (hβ : 0 ≤ β) (hL : 0 ≤ L) (h : |x-y| ≤ L) :
    |g x - g y| ^ q ≤ L ^ (1+β) * jump g q β x y := by
  by_cases he : x = y
  · rw [he,sub_self,abs_zero,zero_rpow hq.ne']
    exact mul_nonneg (by positivity) (jump_nn ..)
  have hp : 0 < |x-y| ^ (1+β) := by
    exact rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr he)) _
  calc
    _ = |x-y| ^ (1+β) * jump g q β x y := (mul_div_cancel₀ _ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) h (by linarith))
      (jump_nn ..)

lemma jump_integral (hg : Continuous g) (hq : 0 < q) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hJ : IntegrableOn (jump g q β x) (Ioo a b))
    {u v : ℝ} (hs : Ioo u v ⊆ Ioo a b) (h : ∀ y ∈ Ioo u v, |x-y| ≤ L) :
    (∫ y in Ioo u v, |g x - g y| ^ q) ≤ L ^ (1+β) * ∫ y in Ioo a b, jump g q β x y := by
  have hc : Continuous (fun y => |g x - g y|^q) := cpow (continuous_const.sub hg) hq.le
  have ht := setIntegral_mono_on (cint (a := u) (b := v) hc)
    ((hJ.mono_set hs).const_mul (L^(1+β))) measurableSet_Ioo
    (fun y hy => jump_bound g hq hβ hL (h y hy))
  rw [integral_const_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hJ
    (.of_forall (jump_nn g q β x)) (.of_forall hs)) (by positivity))

lemma far (hg : Continuous g) (hq : 1 ≤ q) (hβ : 0 ≤ β)
    (hm : (∫ y in Ioo a b, g y) = 0) (hx : x ∈ Ioo a b)
    (hJ : IntegrableOn (jump g q β x) (Ioo a b)) {K : ℝ} (hK : 0 < K)
    (hk : b - a ≤ K * (x-a)) :
    |g x|^q * (x-a)^(-β) ≤ K^β * ∫ y in Ioo a b, jump g q β x y := by
  have hr := sub_pos.mpr hx.1
  have hp := sub_pos.mpr (hx.1.trans hx.2)
  have hd := (meanZero hg hq (hx.1.trans hx.2) hm x).trans
    (jump_integral hg (zero_lt_one.trans_le hq) hβ hp.le hJ Subset.rfl
      (fun y hy => abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩))
  rw [rpow_add hp, rpow_one, mul_assoc] at hd
  have he := (le_of_mul_le_mul_left hd hp).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le hk hβ) (integral_nonneg (jump_nn g q β x)))
  rw [mul_rpow hK.le hr.le] at he
  rw [rpow_neg hr.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hr _)]
  convert he using 1
  ring

end FLRW.Hardy
