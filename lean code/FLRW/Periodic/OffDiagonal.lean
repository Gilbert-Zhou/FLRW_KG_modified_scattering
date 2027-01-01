import FLRW.Periodic.Anti
import FLRW.Periodic.Mean

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

namespace Model
open Periodic
variable (M : Model d)


def offMean (y : ℝ) (z : ℂ) := M.pickAnti (M.movingMean y z)
def K₁ (φ y : ℝ) (z : ℂ) := M.pickAnti (M.K₂ φ y z)
def K₁slow (φ y : ℝ) (z : ℂ) := M.pickAnti (M.slowD φ y z)
def offCoeff (φ y : ℝ) (z : ℂ) :=
  phasor (-2*φ) * ↑(M.p * |massObservation φ (phase M.κ M.k y z)|^M.k)

lemma K₁_periodic (y : ℝ) (z : ℂ) : Function.Periodic (fun φ => M.K₁ φ y z) (2*π) :=
  fun t => congrArg M.pickAnti (M.K₂_periodic y z t)

lemma K₁_fast (φ y : ℝ) (z : ℂ) :
    HasDerivAt (fun x => M.K₁ x y z) (M.offCoeff φ y z - M.offMean y z) φ := by
  have h := M.pickAnti.hasFDerivAt.comp_hasDerivAt φ (M.K₂_fast φ y z)
  rw [fastD,oscillatoryD,map_sub,M.pickAnti_force] at h
  exact h

lemma K₁_slow (φ y : ℝ) (z : ℂ) :
    HasDerivAt (fun x => M.K₁ φ x z) (M.K₁slow φ y z) y :=
  M.pickAnti.hasFDerivAt.comp_hasDerivAt y (M.K₂_slow φ y z)

lemma offMean_deriv (y : ℝ) (z : ℂ) :
    HasDerivAt (fun x => M.offMean x z) (M.pickAnti (M.movingMeanRate y z)) y :=
  M.pickAnti.hasFDerivAt.comp_hasDerivAt y (M.movingMean_deriv y z)

lemma K₁_le (φ y : ℝ) (z : ℂ) :
    ‖M.K₁ φ y z‖ ≤ ‖M.pickAnti‖*(M.bandPrimConst * ‖z‖^M.k) :=
  (M.pickAnti.le_opNorm _).trans (mul_le_mul_of_nonneg_left (M.K₂_le φ y z) (norm_nonneg _))

lemma K₁slow_le (φ y : ℝ) (z : ℂ) :
    ‖M.K₁slow φ y z‖ ≤ ‖M.pickAnti‖*(M.bandSlowConst * (‖z‖^M.k)^2) :=
  (M.pickAnti.le_opNorm _).trans (mul_le_mul_of_nonneg_left (M.slowD_le φ y z) (norm_nonneg _))

end Model
end FLRW
