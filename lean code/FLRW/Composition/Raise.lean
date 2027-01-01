import FLRW.Composition.Gap

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
variable {d : ℕ} {u : CField d} {R A S b L D t : ℝ}

lemma InBall.raise (h : InBall R u) (hr : 0 ≤ R) (hb : b ≤ S) (hu : InH b 0 u) :
    HBound S 0 u ((1+R)^(S-b) * hNorm b 0 u) := by
  refine hBound_of_fourier hu (by positivity) ?_
  filter_upwards [h] with ξ hx
  rcases le_or_gt ‖ξ‖ R with hξ | hξ
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [weight_noLog,weight_noLog]
    have he := (bracket_le_add ξ).trans (add_le_add le_rfl hξ)
    exact le_trans (le_of_eq (show bracket ξ^S = bracket ξ^(S-b) * bracket ξ^b by
      rw [← rpow_add (bracket_pos ξ),sub_add_cancel])) (mul_le_mul_of_nonneg_right
        (rpow_le_rpow (bracket_pos ξ).le he (sub_nonneg.mpr hb)) (rpow_nonneg (bracket_pos ξ).le _))
  · simp [hx hξ]

lemma InBall.stretch (h : InBall R u) (a : ℝ) : InBall R (FLRW.stretch a u) := by
  unfold InBall FLRW.stretch
  rw [map_smul]
  filter_upwards [h,Lp.coeFn_smul (a:ℂ) (FT u)] with ξ hx he hξ
  rw [he,Pi.smul_apply,hx hξ,smul_zero]

lemma InBall.scale_bound (h : InBall (A*t^D) u) (ha : 0 ≤ A) (ht : 1 ≤ t)
    (hd : 0 ≤ D) (hb : b ≤ S) (hu : HBound b 0 u L) :
    HBound S 0 u (((1+A)^(S-b) * L) * t^(D*(S-b))) := by
  have ht0 := zero_lt_one.trans_le ht
  have hl := hu.nonneg
  apply (h.raise (by positivity) hb hu.1).mono
  have he : 1+A*t^D ≤ (1+A)*t^D := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_rpow ht hd) le_rfl
  refine (mul_le_mul (rpow_le_rpow (by positivity) he (sub_nonneg.mpr hb))
    hu.2 (hNorm_nonneg _ _ _) (by positivity)).trans_eq ?_
  rw [mul_rpow (by positivity : 0 ≤ 1+A) (by positivity),← rpow_mul ht0.le]
  ring

end FLRW
