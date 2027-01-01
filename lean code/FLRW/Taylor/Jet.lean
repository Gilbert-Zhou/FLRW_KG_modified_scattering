import FLRW.Taylor.SplitIntegral

/-! Bounds on a unit ball, allowing a separate scaling variable Y.
Only a third finite difference on a punctured ball is used. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
namespace FLRW.Taylor

def stencil (w a b c : ℂ) := (c-w) - 3*(b-w) + 3*(a-w)

def osc (F : ℂ → ℂ) (w h : ℂ) :=
  stencil (F w) (F (w+h)) (F (w+(2:ℝ) • h)) (F (w+(3:ℝ) • h))

abbrev Der := ℂ →L[ℝ] ℂ

structure Jet (γ K Y : ℝ) (F : ℂ → ℂ) (D : ℂ → Der) : Prop where
  gamma : 0 < γ
  subunit : γ ≤ 1
  pos : 0 < K
  scale : 1 ≤ Y
  deriv : ∀ w, HasFDerivAt F (D w) w
  size : ∀ w, ‖w‖ ≤ 1 → ‖F w‖ ≤ K * ‖w‖
  bounded : ∀ w, ‖w‖ ≤ 2 → ‖D w‖ ≤ K * Y
  holder : ∀ w v, ‖w‖ ≤ 1 → ‖v-w‖ ≤ 1 →
    ‖D v-D w‖ ≤ K * Y * (Y*‖v-w‖)^γ
  cubic : ∀ w h, 0 < ‖w‖ → ‖w‖ ≤ 1 → 6 * ‖h‖ ≤ ‖w‖ →
    ‖osc F w h‖ ≤ K * ‖w‖^(γ-2) * (Y*‖h‖)^3

variable {F : ℂ → ℂ} {D : ℂ → Der} {γ K Y R : ℝ} {w a b : ℂ}

def residual (F : ℂ → ℂ) (D : ℂ → Der) (w a : ℂ) :=
  F (w+a) - F w - D w a

lemma Jet.cont (h : Jet γ K Y F D) : Continuous F :=
  continuous_iff_continuousAt.mpr fun _ => (h.deriv _).continuousAt

lemma Jet.scale_pos (h : Jet γ K Y F D) : 0 < Y := zero_lt_one.trans_le h.scale

lemma Jet.residual_lip (h : Jet γ K Y F D) (hw : ‖w‖ ≤ 1)
    (ha : ‖w+a‖ ≤ 2) (hb : ‖w+b‖ ≤ 2) :
    ‖residual F D w a - residual F D w b‖ ≤ 2*K*Y*‖a-b‖ := by
  have hc := (convex_closedBall (0:ℂ) 2).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (h.deriv x).hasFDerivWithinAt) (fun x hx => h.bounded x (by simpa using hx))
    (show w+b ∈ closedBall (0:ℂ) 2 by simpa) (show w+a ∈ closedBall (0:ℂ) 2 by simpa)
  rw [add_sub_add_left_eq_sub] at hc
  have hd := (D w).le_of_opNorm_le (h.bounded w (by linarith)) (a-b)
  rw [residual,residual,sub_sub_sub_comm,sub_sub_sub_cancel_right,
    ← map_sub]
  exact (norm_sub_le _ _).trans (by linarith)

lemma Jet.residual_holder (h : Jet γ K Y F D) (hw : ‖w‖ ≤ 1) (hr : R ≤ 1)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖residual F D w a - residual F D w b‖ ≤ K*Y*(Y*R)^γ*‖a-b‖ := by
  let P := fun v : ℂ => F (w+v) - F w - D w v
  have hd (v : ℂ) : HasFDerivAt P (D (w+v)-D w) v := by
    have hv : HasFDerivAt (fun t : ℂ => w+t) (ContinuousLinearMap.id ℝ ℂ) v :=
      (hasFDerivAt_id (𝕜 := ℝ) v).const_add w
    exact (((h.deriv _).comp v hv).sub_const (F w)).sub (D w).hasFDerivAt
  have hp := h.scale_pos
  have hk := h.pos
  have he (v : ℂ) (hv : v ∈ closedBall (0:ℂ) R) :
      ‖D (w+v)-D w‖ ≤ K*Y*(Y*R)^γ := by
    have hx : ‖w+v-w‖ ≤ R := by simpa using hv
    exact (h.holder _ _ hw (hx.trans hr)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hx hp.le) h.gamma.le) (by positivity))
  exact (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _ => (hd v).hasFDerivWithinAt) he (by simpa using hb) (by simpa using ha)

end FLRW.Taylor
