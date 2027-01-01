import FLRW.Evolution.Window
import FLRW.Evolution.Ball

noncomputable section
open Real Filter Set Topology MeasureTheory
open scoped BoundedContinuousFunction
namespace FLRW.Model.Window
variable {d : ℕ} {M : Model d} {s r C R : ℝ} {I : Set ℝ}
  {u v : CField d} (h : M.Window s r C R I)
  {a b : ℝ →ᵇ CField d}
include h

lemma step_bound (E : Set ℝ) (hu : HBound s r u (R/2))
    (ha : a ∈ pathBall d s r R) (y : ℝ) :
    HBound s r (anchored E u (M.cropped I a) y) R := by
  have hi := h.integral a.continuous ha
  exact ((hu.add (hi (Iic y))).sub (hi E)).mono (by linarith)

lemma integral_sub (ha : a ∈ pathBall d s r R) (hb : b ∈ pathBall d s r R) (E : Set ℝ) :
    ‖(∫ y in E, M.cropped I a y) - (∫ y in E, M.cropped I b y)‖ ≤ 1/4 * dist a b := by
  rw [← MeasureTheory.integral_sub (h.strong a.continuous ha).low.integrableOn
    (h.strong b.continuous hb).low.integrableOn]
  refine (norm_integral_le_of_norm_le (h.integrable.mul_const (dist a b)).integrableOn ?_).trans ?_
  · filter_upwards with y
    refine (h.diff ha hb y).trans (mul_le_mul_of_nonneg_left ?_ (h.nn y))
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist y
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h.budget E) dist_nonneg

lemma step_dist (E : Set ℝ) (u v : CField d) (ha : a ∈ pathBall d s r R)
    (hb : b ∈ pathBall d s r R) (y : ℝ) :
    dist (anchored E u (M.cropped I a) y) (anchored E v (M.cropped I b) y) ≤
    dist u v + 1/2 * dist a b := by
  rw [dist_eq_norm,dist_eq_norm u v,anchored,anchored]
  have ht (X Y A B : CField d) : u+X-A-(v+Y-B) = u-v+(X-Y)-(A-B) := by abel
  rw [ht]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl (h.integral_sub ha hb (Iic y)))) (h.integral_sub ha hb E)).trans ?_
  exact le_of_eq (by ring)

end FLRW.Model.Window
