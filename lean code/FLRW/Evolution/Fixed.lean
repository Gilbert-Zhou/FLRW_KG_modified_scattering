import FLRW.Evolution.Step

noncomputable section
open Real Filter Set Topology MeasureTheory
open scoped BoundedContinuousFunction NNReal
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r C R : ℝ} {I E : Set ℝ} {u v : CField d}
  {a b : Amplitude d}

structure Fixed (M : Model d) (s r R : ℝ) (I E : Set ℝ) (u : CField d) (a : Amplitude d) : Prop where
  cont : Continuous a
  bound : ∀ y, HBound s r (a y) R
  eq : ∀ y, a y = anchored E u (M.cropped I a) y

namespace Window
variable (h : M.Window s r C R I)

def step (h : M.Window s r C R I) (E : Set ℝ) (hu : HBound s r u (R/2))
    (a : pathBall d s r R) : pathBall d s r R :=
  toPathBall h.weight (anchored E u (M.cropped I a.val))
    (anchored_continuous (h.strong a.val.continuous a.property).low E u)
    (h.step_bound E hu a.property)

include h

lemma contract (E : Set ℝ) (hu : HBound s r u (R/2)) :
    ContractingWith (1/2 : ℝ≥0) (h.step E hu) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro a b
  change dist (h.step E hu a).val (h.step E hu b).val ≤ _ * dist a.val b.val
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro y
  have h1 := h.step_dist E u u a.property b.property y
  rw [dist_self,zero_add] at h1
  push_cast
  exact h1

theorem fixed (E : Set ℝ) (hu : HBound s r u (R/2)) :
    ∃ a : Amplitude d, M.Fixed s r R I E u a := by
  letI : CompleteSpace (pathBall d s r R) := isClosed_pathBall.isComplete.completeSpace_coe
  obtain ⟨z⟩ := pathBall_nonempty (d := d) (s := s) (r := r) h.rad
  obtain ⟨a,ha,_⟩ := (h.contract E hu).exists_fixedPoint z (edist_ne_top _ _)
  refine ⟨a.val,a.val.continuous,a.property,fun y => ?_⟩
  exact congrArg (fun b : pathBall d s r R => b.val y) (show h.step E hu a = a from ha).symm

theorem stability (ha : M.Fixed s r R I E u a) (hb : M.Fixed s r R I E v b) (t : ℝ) :
    ‖a t-b t‖ ≤ 2 * ‖u-v‖ := by
  let A := (toPathBall h.weight a ha.cont ha.bound).val
  let B := (toPathBall h.weight b hb.cont hb.bound).val
  have h1 : dist A B ≤ dist u v + 1/2 * dist A B := by
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro y
    change dist (a y) (b y) ≤ _
    rw [ha.eq y,hb.eq y]
    exact h.step_dist E u v (a := A) (b := B) ha.bound hb.bound y
  rw [← dist_eq_norm,← dist_eq_norm]
  refine (BoundedContinuousFunction.dist_coe_le_dist (f := A) (g := B) t).trans ?_
  linarith

end Window
end FLRW.Model
