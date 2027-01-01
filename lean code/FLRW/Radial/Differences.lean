import FLRW.Radial.Annulus

/-! Iterated differences estimated by the mean value theorem on shrinking balls. -/
noncomputable section
open Real Set Metric Filter Topology
namespace FLRW.Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℂ → E} {D : ℂ → ℂ →L[ℝ] E} {w x : ℂ} {r C : ℝ}

def inc (h : ℂ) (F : ℂ → E) (x : ℂ) := F (x+h) - F x

def OnBall (F : ℂ → E) (D : ℂ → ℂ →L[ℝ] E) (w : ℂ) (r : ℝ) :=
  ∀ x, ‖x-w‖ ≤ r → HasFDerivAt F (D x) x

def LimitOn (F : ℂ → E) (w : ℂ) (r C : ℝ) :=
  ∀ x, ‖x-w‖ ≤ r → ‖F x‖ ≤ C

lemma shift_mem (h : ℂ) (hx : ‖x-w‖ ≤ r-‖h‖) : ‖x+h-w‖ ≤ r := by
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith)

lemma OnBall.shift (hd : OnBall F D w r) (h : ℂ) :
    OnBall (inc h F) (inc h D) w (r-‖h‖) := by
  intro x hx
  have ht : HasFDerivAt (fun t => t + h) (ContinuousLinearMap.id ℝ ℂ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).add_const h
  exact ((hd _ (shift_mem h hx)).comp x ht).sub (hd x (by linarith [norm_nonneg h]))

lemma OnBall.increment (hd : OnBall F D w r) (hC : LimitOn D w r C) (h : ℂ) :
    LimitOn (inc h F) w (r-‖h‖) (C*‖h‖) := by
  intro x hx
  have ha : x ∈ closedBall w r := by
    rw [mem_closedBall,dist_eq_norm]
    linarith [norm_nonneg h]
  have hb : x+h ∈ closedBall w r := by
    rw [mem_closedBall,dist_eq_norm]
    exact shift_mem h hx
  have he := (convex_closedBall w r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hd z (by rwa [mem_closedBall,dist_eq_norm] at hz)).hasFDerivWithinAt)
    (fun z hz => hC z (by rwa [mem_closedBall,dist_eq_norm] at hz)) ha hb
  simpa only [add_sub_cancel_left,inc] using he

lemma SmoothAway.onBall (hf : SmoothAway F) (hw : ‖w‖ = 1) :
    OnBall F (fderiv ℝ F) w (1/2) :=
  fun _ hx => (hf.differentiable (annulus_mem hw hx)).hasFDerivAt

lemma SmoothAway.lipschitz (hf : SmoothAway F) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ w v : ℂ, ‖w‖ = 1 → ‖v-w‖ ≤ 1/2 → ‖F v-F w‖ ≤ C*‖v-w‖ := by
  obtain ⟨C,hc,hC⟩ := hf.next.bounded
  refine ⟨C,hc,?_⟩
  intro w v hw hv
  have hl : LimitOn (fderiv ℝ F) w (1/2) C := fun x hx => hC x (annulus_mem hw hx)
  have he := (hf.onBall hw).increment hl (v-w) w (by rw [sub_self,norm_zero]; linarith)
  simpa only [inc,add_sub_cancel] using he

end FLRW.Radial
