import FLRW.Paralinear.Derivative

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

open Metric
structure DiscJet (F : ℂ → ℂ) (D : ℂ → Der) (θ L C H : ℝ) : Prop where
  pos : 0 < θ
  nonneg : 0 ≤ C
  cost : 0 ≤ H
  cont : Continuous D
  deriv : ∀ z, HasFDerivAt F (D z) z
  size : ∀ z : ℂ, ‖z‖ ≤ L → ‖D z‖ ≤ C
  holder : ∀ z w : ℂ, ‖z‖ ≤ L → ‖w‖ ≤ L → ‖D z-D w‖ ≤ H * ‖z-w‖^θ

namespace DiscJet
open Smoothing
variable {F : ℂ → ℂ} {D : ℂ → Der} {r : ℝ} {w z : ℂ}
  (h : DiscJet F D θ L C H)

include h

lemma rem (hz : ‖z‖ ≤ L) (hw : ‖w‖ ≤ L) (he : ‖z-w‖ ≤ r) :
    ‖F z-F w-D w (z-w)‖ ≤ H*r^θ*‖z-w‖ := by
  let G := fun x => F x - D w x
  let s := closedBall (0:ℂ) L ∩ closedBall w r
  have hg (x : ℂ) : HasFDerivAt G (D x-D w) x := (h.deriv _).sub (D w).hasFDerivAt
  have hb (x : ℂ) (hx : x ∈ s) : ‖D x-D w‖ ≤ H*r^θ := by
    have hx' : ‖x-w‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hx.2
    exact (h.holder _ _ (by simpa using hx.1) hw).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) hx' h.pos.le) h.cost)
  have hz' : z ∈ s := ⟨by simpa,by simpa only [mem_closedBall,dist_eq_norm] using he⟩
  have hw' : w ∈ s := ⟨by simpa,by simpa using (norm_nonneg _).trans he⟩
  have ha := ((convex_closedBall (0:ℂ) L).inter (convex_closedBall w r)
    ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hg x).hasFDerivWithinAt) hb hw' hz'
  rw [map_sub,sub_sub_sub_comm]
  exact ha

lemma matrix (hu : u ∈ Smoothing.ball d L) : MatrixBound (fun x => D (u x)) C :=
  derivative_matrix h.cont hu h.size

lemma bound (hu : u ∈ Smoothing.ball d L) (w : CField d) : ‖df D u w‖ ≤ C * ‖w‖ :=
  (h.matrix hu).bound w

lemma diff (hu : u ∈ Smoothing.ball d L) (hv : v ∈ Smoothing.ball d L)
    (hr : u-v ∈ Smoothing.ball d r) (w : CField d) :
    ‖df D u w - df D v w‖ ≤ H*r^θ*‖w‖ := by
  refine (h.matrix hu).diff (h.matrix hv) ?_ w
  filter_upwards [hu,hv,hr,Lp.coeFn_sub u v] with x h1 h2 h3 h4
  rw [h4,Pi.sub_apply] at h3
  exact (h.holder _ _ h1 h2).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) h3 h.pos.le) h.cost)

lemma residual {f g : CField d} (hu : u ∈ Smoothing.ball d L) (hv : v ∈ Smoothing.ball d L)
    (hr : u-v ∈ Smoothing.ball d r) (hf : Acts F u f) (hg : Acts F v g) :
    ‖f-g-df D v (u-v)‖ ≤ H*r^θ*‖u-v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu,hv,hr,hf,hg,(h.matrix hv).acts (u-v),Lp.coeFn_sub u v,Lp.coeFn_sub f g,
    Lp.coeFn_sub (f-g) (df D v (u-v))] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h7,Pi.sub_apply] at h3
  change df D v (u-v) x = _ at h6
  simp only [h9,h8,Pi.sub_apply,h4,h5,h6,h7]
  exact h.rem h1 h2 h3

end DiscJet
end FLRW
