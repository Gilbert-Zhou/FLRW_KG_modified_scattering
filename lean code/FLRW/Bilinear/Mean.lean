import FLRW.Bilinear.Step

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma mean_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℂ → E} (h : DerivativeBound F e K) (hk : 0 ≤ K) (he : e ∈ Icc (0:ℝ) 1)
    (hd : ∀ v, 0 < ‖v‖ → ‖v‖ ≤ 1 → DifferentiableAt ℝ F v)
    (hw : 0 < ‖w‖) (hw₁ : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hδ : ‖v-w‖ ≤ ‖w‖/2) :
    ‖F v-F w‖ ≤ K*(4*‖w‖^(e-2))*‖v-w‖ := by
  let U := closedBall (0:ℂ) 1 ∩ closedBall w (‖w‖/2)
  have hc : Convex ℝ U := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hU (x : ℂ) (hx : x ∈ U) : ‖w‖/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
    simp only [U,mem_inter_iff,mem_closedBall,dist_eq_norm,sub_zero] at hx
    exact ⟨by linarith [norm_sub_norm_le w x,norm_sub_rev w x],hx.1⟩
  have hp (x : ℂ) (hx : x ∈ U) : 0 < ‖x‖ := (half_pos hw).trans_le (hU x hx).1
  have hC (x : ℂ) (hx : x ∈ U) : ‖fderiv ℝ F x‖ ≤ K*(4*‖w‖^(e-2)) := by
    refine (h _ (hp x hx) (hU x hx).2).trans (mul_le_mul_of_nonneg_left ?_ hk)
    exact (rpow_le_rpow_of_nonpos (half_pos hw) (hU x hx).1
      (by linarith [he.2] : e-2 ≤ 0)).trans (derivative_power he hw)
  exact hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hd x (hp x hx) (hU x hx).2).hasFDerivAt.hasFDerivWithinAt) hC
    (show w ∈ U by simp [U,hw₁,(half_pos hw).le]) (show v ∈ U by simp [U,dist_eq_norm,hδ,hv])

lemma Bounds.change (h : Bounds T e K) (hw : 0 < ‖w‖) (hwv : ‖w‖ ≤ ‖v‖)
    (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : t ≤ 1 → ‖v-w‖ ≤ 3*‖w‖*t) :
    ‖T v-T w‖ ≤ 12*K*‖w‖^(e-1)*min 1 t := by
  have hk := h.nonneg
  have hw₁ := hwv.trans hv
  have hsm : ‖T v-T w‖ ≤ 2*K*‖w‖^(e-1) := by
    refine (norm_sub_le (T v) (T w)).trans ?_
    linarith only [h.smaller hw hwv hv,h.val_bound _ hw hw₁]
  have hn := mul_nonneg hk (rpow_nonneg hw.le (e-1))
  rcases le_total 1 t with h1|h1
  · rw [min_eq_left h1,mul_one];linarith
  rw [min_eq_right h1]
  rcases le_total (1/6) t with ht'|ht'
  · linarith only [hsm,mul_le_mul_of_nonneg_left ht' hn]
  have hs := mean_bound h.derivative hk h.exponent h.smooth hw hw₁ hv
    (show ‖v-w‖ ≤ ‖w‖/2 by linarith only [ht h1,mul_le_mul_of_nonneg_left ht' hw.le])
  refine hs.trans ((mul_le_mul_of_nonneg_left (ht h1) (by positivity)).trans_eq ?_)
  rw [show e-1=e-2+1 by ring,rpow_add hw,rpow_one]
  ring

end FLRW.Bilinear
