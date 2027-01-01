import FLRW.LongRange.Residual
import FLRW.Flow.HarmonicMean

/-! Two independent real tests at the mass frequency, with the same
spatial probe. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d)

def massPeriod := 2 * π / M.m
def massCos (t : ℝ) := cos (M.m*t)
def massSin (t : ℝ) := sin (M.m*t)

theorem massPeriod_pos : 0 < M.massPeriod :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) M.mass

@[simp] theorem mass_mul_period : M.m * M.massPeriod = 2 * π := by
  rw [massPeriod,mul_div_cancel₀ _ M.mass.ne']

theorem carrier_periodic : Function.Periodic M.carrierWave M.massPeriod := by
  intro t
  change phasor (M.m*(t+M.massPeriod)) = phasor (M.m*t)
  rw [mul_add,M.mass_mul_period,phasor_periodic _]

theorem massCos_periodic : Function.Periodic M.massCos M.massPeriod := by
  intro t
  simp only [massCos,mul_add,M.mass_mul_period,Real.cos_add_two_pi]

theorem massSin_periodic : Function.Periodic M.massSin M.massPeriod := by
  intro t
  simp only [massSin,mul_add,M.mass_mul_period,Real.sin_add_two_pi]

theorem massCos_deriv (t : ℝ) : HasDerivAt M.massCos (-M.m * M.massSin t) t := by
  have h := ((hasDerivAt_id' t).const_mul M.m).cos
  unfold massCos massSin
  convert h using 1
  ring

theorem massSin_deriv (t : ℝ) : HasDerivAt M.massSin (M.m * M.massCos t) t := by
  have h := ((hasDerivAt_id' t).const_mul M.m).sin
  unfold massCos massSin
  convert h using 1
  ring

theorem massCos_cont : Continuous M.massCos := by unfold massCos; fun_prop
theorem massSin_cont : Continuous M.massSin := by unfold massSin; fun_prop

theorem free_periodic (B : CField d) :
    Function.Periodic (fun t => M.C₀ t B) M.massPeriod := fun t => by
  simp only [C₀,M.carrier_periodic t]

theorem harm_time_integral (z : ℂ) :
    (∫ t in (0:ℝ)..M.massPeriod, M.firstHarmonic z (M.m*t)) =
      ((4:ℝ)*M.quarterIntegral/M.m) • M.polarPower z := by
  rw [intervalIntegral.integral_comp_mul_left _ M.mass.ne',mul_zero,M.mass_mul_period,
    M.firstHarmonic_integral,Complex.real_smul,Complex.real_smul]
  push_cast
  ring

end FLRW.Model
