import FLRW.Flow.HarmonicMean
import Manuscript.FLRW_KG_Core

/-! Normalization in (3.3) and the scalar flow. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d)

def forcingPhase (t : ℝ) (z : ℂ) : ℂ :=
  (-Complex.I * M.lam / M.m) * M.firstHarmonic z t

def resonantField (z : ℂ) := (-Complex.I * M.κ) * M.polarPower z

theorem firstHarmonic_periodic (z : ℂ) : Function.Periodic (M.firstHarmonic z) (2*π) := by
  rw [two_mul]
  exact (M.firstHarmonic_pi z).add_period (M.firstHarmonic_pi z)

theorem forcingPhase_periodic (z : ℂ) : Function.Periodic (fun t => M.forcingPhase t z) (2*π) := by
  intro t
  simp only [forcingPhase,M.firstHarmonic_periodic z t]

theorem forcingPhase_cont (z : ℂ) : Continuous fun t => M.forcingPhase t z :=
  continuous_const.mul (M.firstHarmonic_cont z)

theorem resonantMean (z : ℂ) :
    periodMean (2*π) (fun t => M.forcingPhase t z) = M.resonantField z := by
  rw [periodMean,Complex.real_smul]
  unfold forcingPhase resonantField
  rw [intervalIntegral.integral_const_mul,M.firstHarmonic_integral]
  have he : M.κ = 2 * M.lam / (π * M.m) * M.quarterIntegral := rfl
  rw [he]
  push_cast
  have hm := Complex.ofReal_ne_zero.mpr M.mass.ne'
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  ring

theorem phase_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun x => phase M.κ M.k x z)
      (M.resonantField (phase M.κ M.k t z)) t := by
  have hd := (((hasDerivAt_id' t).const_mul (-M.κ)).mul_const (‖z‖^M.k))
  have h := (((hd.ofReal_comp).mul_const Complex.I).cexp).const_mul z
  rw [resonantField,polarPower,norm_phase,Complex.real_smul]
  unfold phase
  convert h using 1
  push_cast
  ring

end FLRW.Model
