import FLRW.Bilinear.Powers

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma size_sq (e : ℝ) (ha : 0 ≤ A) (B : ℝ) :
    size e A B ^ 2 = A^((e-1)*2)*B^(4:ℝ) := by
  rw [size,mul_pow,← rpow_mul_natCast ha,Nat.cast_ofNat,← pow_mul]
  norm_num

lemma Range.zero_bound (h : Range S ρ e) (ha : 0 ≤ A) (h₁ : A ≤ 1)
    (hb : 0 ≤ B) (hz : A = 0 → B = 0) :
    size e A B ^ 2 ≤ (A^(-index S e)*B^(2*S))^(1-zeroFrac S) * (B^2)^zeroFrac S := by
  rcases hb.eq_or_lt with he|hb
  · rw [← he]
    simp only [size,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  have ha' := lt_of_le_of_ne ha (fun ha => hb.ne' (hz ha.symm))
  rw [size_sq _ ha,mul_rpow (rpow_nonneg ha _) (rpow_nonneg hb.le _),
    ← rpow_mul ha,← rpow_mul hb.le,← rpow_natCast_mul hb.le,Nat.cast_ofNat,
    mul_assoc,← rpow_add hb,h.zero_exponents.2]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge ha' h₁ h.zero_exponents.1)
    (rpow_nonneg hb.le _)

lemma Range.first_cost (h : Range S ρ e) (ha : 0 < A) (hb : 0 < B) :
    size e A B ^ 2 * (B/A)^(2*ρ) = A^(-index S e)*B^(2*S) := by
  rw [size_sq _ ha.le,div_rpow hb.le ha.le,div_eq_mul_inv,← rpow_neg ha.le,
    mul_comm (B^(2*ρ)),mul_mul_mul_comm,← rpow_add ha,← rpow_add hb]
  unfold index
  rw [h.order]
  ring_nf

lemma Range.second_cost (h : Range S ρ e) (ha : 0 < A) (h₁ : A ≤ 1) (hb : 0 < B) (hd : 0 ≤ D) :
    size e A B ^ 2 * (D/B)^(2*ρ) ≤
      (A^(-index S e)*B^(2*S))^(1-mixFrac S ρ) * (D^S)^mixFrac S ρ := by
  rw [size_sq _ ha.le,div_rpow hd hb.le,div_eq_mul_inv,← rpow_neg hb.le,
    mul_comm (D^(2*ρ)),← mul_assoc,mul_assoc (A^(_ : ℝ)),← rpow_add hb,
    mul_rpow (rpow_nonneg ha.le _) (rpow_nonneg hb.le _),
    ← rpow_mul ha.le,← rpow_mul hb.le,← rpow_mul hd,h.mix_exponents.2.1,h.mix_exponents.2.2,
    ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_ge ha h₁ h.mix_exponents.1) (by positivity)) (by positivity)

end FLRW.Bilinear
