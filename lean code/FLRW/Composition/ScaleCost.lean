import FLRW.Composition.Gap
noncomputable section
open Real
namespace FLRW.Taylor
variable {S a C B e t Y H L : ℝ}

lemma scale_factor (ha : 0 ≤ a) (hC : 0 ≤ C) (hB : 0 ≤ B) (ht : 1 ≤ t)
    (hy : 0 ≤ Y) (hh : 0 ≤ H) (hY : Y ≤ C*t) (hH : H ≤ B*t^e) (he : a+e ≤ S) :
    Y^a * H ≤ C^a * B * t^S := by
  have ht0 := zero_lt_one.trans_le ht
  calc
    _ ≤ (C*t)^a * (B*t^e) := mul_le_mul (rpow_le_rpow hy hY ha) hH hh (by positivity)
    _ = C^a * B * t^(a+e) := by rw [mul_rpow hC ht0.le,rpow_add ht0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht he) (by positivity)

def scaleCost (S C B L : ℝ) := max (max L (C^S)) (max (C*B) (C^(S/2)*B))

lemma scaleCost_nn (S C B : ℝ) (hl : 0 ≤ L) : 0 ≤ scaleCost S C B L :=
  hl.trans ((le_max_left _ _).trans (le_max_left _ _))

lemma scale_all (hs : 1 < S) (hC : 0 ≤ C) (hB : 0 ≤ B) (ht : 1 ≤ t)
    (hy : 0 ≤ Y) (hh : 0 ≤ H) (hL : 0 ≤ L) (hY : Y ≤ C*t) (hH : H ≤ B*t^e)
    (he : e < S-1) (he' : e < S/2) :
    let Z := scaleCost S C B L * t^S
    L ≤ Z ∧ Y^(2*S) ≤ Z^2 ∧ Y^2 * H^2 ≤ Z^2 ∧ Y^S * H^2 ≤ Z^2 := by
  let Z := scaleCost S C B L * t^S
  have ht0 := zero_lt_one.trans_le ht
  have hs0 := zero_lt_one.trans hs
  have hL' : L ≤ scaleCost S C B L := (le_max_left _ _).trans (le_max_left _ _)
  have h1 : C^S ≤ scaleCost S C B L := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : C*B ≤ scaleCost S C B L := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : C^(S/2)*B ≤ scaleCost S C B L := (le_max_right _ _).trans (le_max_right _ _)
  have hZ : Y^S ≤ Z := by
    refine (rpow_le_rpow hy hY hs0.le).trans ?_
    rw [mul_rpow hC ht0.le]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hZ' : Y*H ≤ Z := by
    have ha := scale_factor zero_le_one hC hB ht hy hh hY hH (show 1+e ≤ S by linarith)
    rw [rpow_one,rpow_one] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hZ'' : Y^(S/2)*H ≤ Z :=
    (scale_factor (by positivity) hC hB ht hy hh hY hH
      (show S/2+e ≤ S by linarith)).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  refine ⟨hL'.trans (le_mul_of_one_le_right (hL.trans hL') (one_le_rpow ht hs0.le)),?_,?_,?_⟩
  · have h := pow_le_pow_left₀ (rpow_nonneg hy _) hZ 2
    rwa [← rpow_mul_natCast hy,Nat.cast_ofNat,mul_comm S] at h
  · simpa only [Z,mul_pow] using pow_le_pow_left₀ (mul_nonneg hy hh) hZ' 2
  · have h := pow_le_pow_left₀ (mul_nonneg (rpow_nonneg hy _) hh) hZ'' 2
    rwa [mul_pow,← rpow_mul_natCast hy,Nat.cast_ofNat,div_mul_cancel₀ S (by norm_num : (2:ℝ) ≠ 0)] at h

end FLRW.Taylor
