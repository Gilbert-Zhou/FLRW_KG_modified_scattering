import FLRW.Taylor.Split

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {a b S A W : ℝ}

def costIntegral (S : ℝ) (F : ℝ → ℝ) :=
  ∫⁻ z, ENNReal.ofReal (diffWeight S z * F z ^ 2)

lemma split_integral_pos (ha : S < a) (hb : b < S) (hA : 0 < A) (hW : 0 < W) :
    costIntegral S (fun z => splitPow a b A (|z| * W)) ≤
      ENNReal.ofReal (splitCost S a b * (A^(2*(b-S)) * W^(2*S))) := by
  let F := fun t : ℝ => t^(-1-2*S) * splitPow a b A (t*W) ^ 2
  have hm : Measurable F := by
    have he := splitPow_meas a b A
    unfold F
    fun_prop
  have h1 (t : ℝ) (ht : 0 < t) (hr : t ≤ A/W) :
      F t ≤ ((A^(b-a))^2 * W^(2*a)) * t^(2*(a-S)-1) := by
    unfold F
    rw [splitPow,ite_eq_left ((le_div_iff₀ hW).mp hr)]
    exact (split_kernel ht hW a S _).le
  have h2 (t : ℝ) (hr : A/W < t) : F t ≤ W^(2*b) * t^(-(2*(S-b))-1) := by
    have ht := (div_pos hA hW).trans hr
    unfold F
    rw [splitPow,ite_eq_right ((div_lt_iff₀ hW).mp hr).not_ge,show -(2*(S-b))=2*(b-S) by ring]
    simpa only [one_mul,one_pow] using (split_kernel ht hW b S 1).le
  have h := Slope.split_power hm (div_pos hA hW) (by linarith : 0 < 2*(a-S))
    (by linarith : 0 < 2*(S-b)) (by positivity) (by positivity) h1 h2
  have ht : W^(2*b) * (A/W)^(-(2*(S-b))) = A^(2*(b-S))*W^(2*S) := by
    simpa only [sub_self,rpow_zero,one_pow,one_mul,show -(2*(S-b))=2*(b-S) by ring]
      using combine_power hA hW b b S
  refine h.trans_eq ?_
  rw [← mul_div_assoc,← mul_div_assoc,combine_power hA hW,ht,splitCost]
  congr 1
  ring

lemma split_integral (hs : 0 < S) (ha : S < a) (hb : b < S) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hz : A = 0 → W = 0) :
    costIntegral S (fun z => splitPow a b A (|z| * W)) ≤
      ENNReal.ofReal (splitCost S a b * (A^(2*(b-S)) * W^(2*S))) := by
  rcases hW.eq_or_lt with he|hw
  · simp only [costIntegral,← he,mul_zero,splitPow,ite_eq_left hA,zero_rpow (hs.trans ha).ne',
      zero_pow (by decide : (2:ℕ) ≠ 0), ENNReal.ofReal_zero,lintegral_zero]
    exact bot_le
  exact split_integral_pos ha hb (lt_of_le_of_ne hA (fun e => hw.ne' (hz e.symm))) hw

end FLRW.Taylor
