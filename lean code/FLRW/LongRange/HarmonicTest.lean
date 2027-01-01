import FLRW.LongRange.ModeTest

/-! Combining the two real tests before interchanging time and space. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {M : Model d} {u w : Path d} {B : CField d}

theorem Model.LongComparison.harmonic_zero (hc : M.LongComparison u w)
    (hp : M.p ≤ M.pc) (hu : M.EnergySolution u) (hw : M.Linear (1/2) w)
    (hB : InH (1/2) 0 B) (hs : ∀ t ≥ (0:ℝ), M.Spectral t B (w t)) (ψ : Probe d) :
    (∫ t in (0:ℝ)..M.massPeriod,
      phasor (-(M.m*t)) * (ψ.nonlinear M (M.C₀ t B) : ℂ)) = 0 := by
  let f := fun t => ψ.nonlinear M (M.C₀ t B)
  have cf : Continuous f := free_test_continuous
    (hB.sobolev M.testExponent_two (M.testExponent_loss hp)) ψ
  have h1 : Continuous (fun t => (↑(M.massCos t * f t) : ℂ)) :=
    Complex.continuous_ofReal.comp (M.massCos_cont.mul cf)
  have h2 : Continuous (fun t => Complex.I * ↑(M.massSin t * f t)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (M.massSin_cont.mul cf))
  obtain ⟨e1,e2⟩ := hc.both_modes hp hu hw hB hs ψ
  have h (t : ℝ) : phasor (-(M.m*t)) * (f t : ℂ) =
      ↑(M.massCos t * f t) - Complex.I * ↑(M.massSin t * f t) := by
    rw [phasor_eq,Real.cos_neg,Real.sin_neg,massCos,massSin]
    push_cast
    ring
  refine Eq.trans (intervalIntegral.integral_congr (fun t _ => h t)) ?_
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  unfold f
  rw [e1,e2]
  simp

theorem Probe.integrate_harmonic (ψ : Probe d) (M : Model d) (B : CField d) (t : ℝ) :
    (∫ x, ψ.val x • M.firstHarmonic (B x) (M.m*t)) =
    phasor (-(M.m*t)) * (ψ.nonlinear M (M.C₀ t B) : ℂ) := by
  rw [nonlinear,← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [realPart_ae (M.carrierWave t • B), Lp.coeFn_smul (M.carrierWave t) B]
    with x h1 h2
  simp only [Model.C₀,h1,h2,Pi.smul_apply,smul_eq_mul,Model.firstHarmonic,
    Complex.real_smul,Complex.ofReal_mul]
  change (ψ.val x:ℂ) * (phasor (-(M.m*t)) * _) =
    phasor (-(M.m*t)) * ((ψ.val x:ℂ) * (M.N (phasor (M.m*t) * B x).re : ℂ))
  ring

end FLRW
