import FLRW.Taylor.Scaled
import FLRW.Flow.RealDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform derivative bounds on a fixed compact annulus. -/
noncomputable section
open scoped ContDiff
open Real Set Metric Filter Topology
namespace FLRW.Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E}

def annulus : Set ℂ := {z | 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

lemma annulus_compact : IsCompact annulus := by
  have he : annulus = closedBall (0:ℂ) 2 ∩ {z | (1:ℝ)/2 ≤ ‖z‖} := by
    ext z
    simp [annulus,and_comm]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

lemma annulus_ne {z : ℂ} (hz : z ∈ annulus) : z ≠ 0 :=
  norm_pos_iff.mp (by linarith [hz.1])

lemma annulus_mem {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z-w‖ ≤ 1/2) : z ∈ annulus := by
  have hu := abs_le.mp (abs_norm_sub_norm_le z w)
  exact ⟨by linarith [hu.1],by linarith [hu.2]⟩

def SmoothAway (F : ℂ → E) : Prop := ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ F z

lemma SmoothAway.next (h : SmoothAway F) : SmoothAway (fderiv ℝ F) := by
  intro z hz
  exact (h z hz).fderiv_right (by simp)

lemma SmoothAway.differentiable (h : SmoothAway F) {z : ℂ} (hz : z ∈ annulus) :
    DifferentiableAt ℝ F z := (h z (annulus_ne hz)).differentiableAt (by simp)

lemma SmoothAway.bounded (h : SmoothAway F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ annulus, ‖F z‖ ≤ C := by
  obtain ⟨C,hC⟩ := annulus_compact.exists_bound_of_continuousOn
    (f := F) (fun z hz => (h z (annulus_ne hz)).continuousAt.continuousWithinAt)
  exact ⟨max 1 C,le_max_left _ _,fun z hz => (hC z hz).trans (le_max_right _ _)⟩

lemma norm_pow_smooth (k : ℝ) : SmoothAway (fun z : ℂ => ‖z‖^k) := by
  intro z hz
  exact (contDiffAt_id.norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)

lemma shear_smooth {d : ℕ} (M : Model d) : SmoothAway M.shear := by
  intro z hz
  have hc : ContDiffAt ℝ ∞ M.radial z :=
    (contDiffAt_const.mul (norm_pow_smooth (M.k-2) z hz)).smul
      (innerSL ℝ).contDiff.contDiffAt
  exact hc.smulRight contDiffAt_id

end FLRW.Radial
