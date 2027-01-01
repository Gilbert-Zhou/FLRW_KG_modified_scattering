import FLRW.Analysis.SobolevLp
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A single even transition on [5/4,7/4]. The low pass equals one inside
the unit ball. The high symbols telescope by the sine and cosine identity. -/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace FLRW.Cutoff
variable {d : ℕ} {x : Space d}

def bump (d : ℕ) : ContDiffBump (0 : Space d) := ⟨5/4,7/4,by norm_num,by norm_num⟩

def phaseAngle (x : Space d) := π/2 * bump d x

def low (x : Space d) := sin (phaseAngle x)
def ringSymbol (x : Space d) := low x * cos (phaseAngle ((2:ℝ) • x))

lemma angle_smooth : ContDiff ℝ ∞ (@phaseAngle d) :=
  contDiff_const.mul (bump d).contDiff

lemma low_smooth : ContDiff ℝ ∞ (@low d) := angle_smooth.sin

lemma ring_smooth : ContDiff ℝ ∞ (@ringSymbol d) :=
  by
    have hD : ContDiff ℝ ∞ (fun x : Space d => (2:ℝ) • x) := by fun_prop
    have h := (angle_smooth.comp hD).cos
    exact (low_smooth (d := d)).mul h

lemma angle_one (hx : ‖x‖ ≤ 5/4) : phaseAngle x = π/2 := by
  have h := (bump d).one_of_mem_closedBall (x := x)
    (by rw [Metric.mem_closedBall,dist_zero_right]; exact hx)
  rw [phaseAngle,h,mul_one]

lemma low_one (hx : ‖x‖ ≤ 5/4) : low x = 1 := by
  rw [low,angle_one hx,Real.sin_pi_div_two]

lemma low_zero (hx : 7/4 ≤ ‖x‖) : low x = 0 := by
  have h := (bump d).zero_of_le_dist (x := x) (by rw [dist_zero_right]; exact hx)
  rw [low,phaseAngle,h,mul_zero,Real.sin_zero]

lemma low_even (x : Space d) : low (-x) = low x := by
  simp only [low,phaseAngle,ContDiffBump.neg]

lemma ring_even (x : Space d) : ringSymbol (-x) = ringSymbol x := by
  simp only [ringSymbol,low_even,smul_neg,phaseAngle,ContDiffBump.neg]

lemma ring_outer (hx : 7/4 ≤ ‖x‖) : ringSymbol x = 0 := by rw [ringSymbol,low_zero hx,zero_mul]

lemma ring_inner (hx : ‖x‖ ≤ 5/8) : ringSymbol x = 0 := by
  have h1 : ‖(2:ℝ) • x‖ ≤ 5/4 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith
  rw [ringSymbol,angle_one h1,Real.cos_pi_div_two,mul_zero]

lemma compact_of_zero {f : Space d → ℝ} {R : ℝ} (hf : ∀ x, R ≤ ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  refine (isCompact_closedBall (0 : Space d) R).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (hf _ h.le))

lemma low_compact : HasCompactSupport (@low d) := compact_of_zero (fun _ hx => low_zero hx)

lemma ring_compact : HasCompactSupport (@ringSymbol d) :=
  compact_of_zero (fun _ hx => ring_outer hx)

lemma ring_sq (x : Space d) :
    ringSymbol x ^ 2 = low x ^ 2 - low ((2:ℝ) • x) ^ 2 := by
  have h2 : ‖(2:ℝ) • x‖ = 2 * ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  have hi : cos (phaseAngle ((2:ℝ) • x))^2 = 1-low ((2:ℝ) • x)^2 :=
    by unfold low; linarith [Real.sin_sq_add_cos_sq (phaseAngle ((2:ℝ) • x))]
  rw [ringSymbol,mul_pow,hi]
  rcases le_total ‖x‖ (5/4) with hx | hx
  · rw [low_one hx]; ring
  · rw [low_zero (show 7/4 ≤ ‖(2:ℝ) • x‖ by linarith)]; ring

end FLRW.Cutoff
