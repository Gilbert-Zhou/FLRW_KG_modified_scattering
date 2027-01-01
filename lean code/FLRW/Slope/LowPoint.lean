import FLRW.Slope.Integration

/-! For S < 2 the near contribution is exactly the fractional L² square function. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {i : Fin d} {g : Space d → ℂ} {q β S M z D : ℝ} {x : Space d}

lemma low_algebra (hD : 0 ≤ D) (hm : 0 < M) (hq : 2 < q) (he : q+β = 2*S)
    (hz : 0 < z) (h : z*D ≤ 2*M) :
    D^q / z^(1+β) ≤ (2*M)^(q-2) * (z^(-1-2*(S-1)) * D^2) := by
  have h1 := rpow_le_rpow (mul_nonneg hz.le hD) h (sub_pos.mpr hq).le
  rw [mul_rpow hz.le hD] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
  have h2 : D^q = D^(q-2) * D^2 := by
    rw [← rpow_two,← rpow_add_of_nonneg hD (sub_pos.mpr hq).le (by norm_num),sub_add_cancel]
  have h3 : z^(q-2) * z^(-1-2*(S-1)) = (z^(1+β))⁻¹ := by
    rw [← rpow_add hz,← rpow_neg hz.le]
    congr 1
    linarith
  rw [h2,div_eq_mul_inv,← h3]
  exact le_of_eq (by ring)

lemma chosen_low (i : Fin d) (g : Space d → ℂ) (x : Space d) (z : ℝ)
    (hm : 0 < M) (hq : 2 < q) (he : q+β = 2*S) :
    chosen i g q β x z ≤ (2*M)^(q-2) * squareStep (S-1) i g x z +
      2^q * outside q β M ‖g x‖ |z| := by
  have hs := squareStep_nonneg (S-1) i g x z
  have ht := outside_nn q β M (norm_nonneg (g x)) (abs_nonneg z)
  unfold chosen
  split
  case isFalse => positivity
  case isTrue h =>
    have hd := increment_half i g x z h
    have hp : 0 < q := by linarith
    rcases le_or_gt (|z| * ‖g x‖) M with hu | hu
    · apply le_add_of_le_of_nonneg _ (by positivity)
      by_cases hz : z = 0
      · rw [variation,hz,zero_smul,add_zero,sub_self,norm_zero,zero_rpow hp.ne',zero_div]
        subst z
        positivity
      exact low_algebra (norm_nonneg _) hm hq he (abs_pos.mpr hz)
        ((mul_le_mul_of_nonneg_left hd (abs_nonneg z)).trans (by linarith))
    apply le_add_of_nonneg_of_le (by positivity)
    rw [variation,outside,ite_eq_left hu,← mul_div_assoc,← mul_rpow (by norm_num) (norm_nonneg _)]
    exact div_le_div_of_nonneg_right (rpow_le_rpow (norm_nonneg _) hd hp.le) (by positivity)

end FLRW.Slope
