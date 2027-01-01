import FLRW.Analysis.Product
import Mathlib.Analysis.Calculus.DSlope

/-! The removable singularity of the phase secant. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW

def phaseSecant (c : ℝ) := dslope (fun t => phasor (t*c)) 0

theorem phasor_deriv_zero (c : ℝ) : HasDerivAt (fun t => phasor (t*c)) (Complex.I*(c:ℂ)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [diffPhase,zero_add,zero_mul,show phasor 0 = 1 by simp [phasor]] using
    diffPhase_limit c

theorem phaseSecant_zero (c : ℝ) : phaseSecant c 0 = Complex.I*(c:ℂ) := by
  rw [phaseSecant,dslope_same,(phasor_deriv_zero c).deriv]

theorem phaseSecant_cont (c : ℝ) : Continuous (phaseSecant c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl|hx
  · exact continuousAt_dslope_same.mpr (phasor_deriv_zero c).differentiableAt
  exact (continuousAt_dslope_of_ne hx).mpr
    (phasor_cont.comp (continuous_id.mul continuous_const)).continuousAt

theorem phaseSecant_bound (c t : ℝ) : ‖phaseSecant c t‖ ≤ |c| := by
  by_cases ht : t = 0
  · simp [ht,phaseSecant_zero]
  rw [phaseSecant,dslope_of_ne _ ht,slope_def_module,sub_zero,zero_mul,
    show phasor 0 = 1 by simp [phasor]]
  exact diffPhase_bound t c

theorem phaseSecant_diff (c s t : ℝ) :
    phasor (t*c) - phasor (s*c) =
      phasor (s*c) * phaseSecant c (t-s) * ((t:ℂ) - (s:ℂ)) := by
  have hh : ((t:ℂ)-(s:ℂ)) * phaseSecant c (t-s) = phasor ((t-s)*c) - 1 := by
    simpa only [sub_zero,zero_mul,Complex.real_smul,Complex.ofReal_sub,phaseSecant,
      show phasor 0 = 1 by simp [phasor]] using
      sub_smul_dslope (fun x => phasor (x*c)) 0 (t-s)
  rw [mul_assoc,mul_comm (phaseSecant _ _),hh,mul_sub,mul_one,← phasor_add,
    show s*c+(t-s)*c = t*c by ring]

end FLRW
