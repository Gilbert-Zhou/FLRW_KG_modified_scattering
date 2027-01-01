import FLRW.Taylor.Converse

/-! A joint power majorant. The inside exponent exceeds S, the outside one is smaller.
The transition radius is A/W, including A = |f| near the zero set. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {a b S A W : ℝ}

def splitPow (a b A t : ℝ) : ℝ :=
  if t ≤ A then A^(b-a) * t^a else t^b

lemma splitPow_nn (a b : ℝ) (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ splitPow a b A t := by unfold splitPow; split <;> positivity

lemma splitPow_meas (a b A : ℝ) : Measurable (splitPow a b A) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)

def splitCost (S a b : ℝ) := 2 * ((2*(a-S))⁻¹ + (2*(S-b))⁻¹)

lemma splitCost_pos (ha : S < a) (hb : b < S) : 0 < splitCost S a b := by
  have := sub_pos.mpr ha
  have := sub_pos.mpr hb
  unfold splitCost
  positivity

lemma split_kernel {t : ℝ} (ht : 0 < t) (hW : 0 < W) (a S C : ℝ) :
    t^(-1-2*S) * (C * (t*W)^a)^2 = (C^2 * W^(2*a)) * t^(2*(a-S)-1) := by
  rw [mul_pow,mul_rpow ht.le hW.le,mul_pow,← rpow_mul_natCast ht.le,← rpow_mul_natCast hW.le,
    Nat.cast_ofNat,show 2*(a-S)-1 = (-1-2*S)+a*2 by ring,rpow_add ht,mul_comm 2 a]
  ring

lemma combine_power (hA : 0 < A) (hW : 0 < W) (a b S : ℝ) :
    ((A^(b-a))^2 * W^(2*a)) * (A/W)^(2*(a-S)) = A^(2*(b-S))*W^(2*S) := by
  rw [div_rpow hA.le hW.le, ← rpow_mul_natCast hA.le,Nat.cast_ofNat,
    show 2*a=2*S+2*(a-S) by ring, rpow_add hW,
    show 2*(b-S)=(b-a)*2+2*(a-S) by ring, rpow_add hA]
  field_simp

end FLRW.Taylor
