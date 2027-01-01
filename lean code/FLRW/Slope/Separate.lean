import FLRW.Slope.Cap

/-! Scale separation of first and second derivative factors. -/
noncomputable section
open Real MeasureTheory Set
namespace FLRW.Slope
variable {q β S A B M : ℝ}

lemma separate (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 < M)
    (hβ : 0 ≤ β) (hs : β < S) (he : q+β = 2*S) :
    A^(q-β) * B^β ≤ M^(-β) * A^(2*S) + M^(S-β) * B^S := by
  have hp := sub_pos.mpr hs
  have he' : q-β = 2*(S-β) := by linarith
  have hx : A^(q-β) = (A^2)^(S-β) := by
    rw [he', ← rpow_natCast_mul ha, Nat.cast_ofNat]
  rw [hx]
  rcases le_total (A^2) (M*B) with h | h
  · apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_right (rpow_le_rpow (sq_nonneg _) h hp.le)
      (rpow_nonneg hb _)).trans_eq ?_
    rw [mul_rpow hm.le hb, mul_assoc,← rpow_add_of_nonneg hb hp.le hβ,sub_add_cancel]
  apply le_add_of_le_of_nonneg _ (by positivity)
  have ht : B ≤ M⁻¹ * A^2 := (le_inv_mul_iff₀ hm).mpr h
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hb ht hβ) (by positivity)).trans_eq ?_
  rw [mul_rpow (by positivity) (sq_nonneg _),inv_rpow hm.le, rpow_neg hm.le,mul_left_comm,
    ← rpow_add_of_nonneg (sq_nonneg A) hp.le hβ,sub_add_cancel,
    ← rpow_natCast_mul ha,Nat.cast_ofNat]

end FLRW.Slope
