import FLRW.LongRange.HarmonicIntegrable

/-! Recover the polar power against every real test. The fundamental
lemma is applied to a complex-valued locally integrable function. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {M : Model d} {u w : Path d} {B : CField d}

theorem Probe.harmonic_swap (ψ : Probe d) {C : ℝ} (h : QBound M.testExponent B C) :
    (∫ t in (0:ℝ)..M.massPeriod,
      phasor (-(M.m*t)) * (ψ.nonlinear M (M.C₀ t B) : ℂ)) =
      ((4:ℝ)*M.quarterIntegral/M.m) • ∫ x, ψ.val x • M.polarPower (B x) := by
  let F := fun (t : ℝ) (x : Space d) => ψ.val x • M.firstHarmonic (B x) (M.m*t)
  have hi : Integrable (Function.uncurry F) ((testTime M).prod volume) :=
    ψ.harmonic_integrable h
  rw [intervalIntegral.integral_of_le M.massPeriod_pos.le]
  refine Eq.trans ?_ ((integral_integral_swap (f := F) hi).trans ?_)
  · exact integral_congr_ae (Eventually.of_forall fun t => (ψ.integrate_harmonic M B t).symm)
  · rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [F,testTime]
    rw [← intervalIntegral.integral_of_le M.massPeriod_pos.le,intervalIntegral.integral_smul,
      M.harm_time_integral,smul_comm]

namespace Model

theorem LongComparison.amp_zero (hc : M.LongComparison u w)
    (hp : M.p ≤ M.pc) (hu : M.EnergySolution u) (hw : M.Linear (1/2) w)
    (hB : InH (1/2) 0 B) (hs : ∀ t ≥ (0:ℝ), M.Spectral t B (w t)) : B = 0 := by
  have hq := hB.sobolev M.testExponent_two (M.testExponent_loss hp)
  have he : ∀ ψ : Probe d, (∫ x, ψ.val x • M.polarPower (B x)) = 0 := by
    intro ψ
    have h := hc.harmonic_zero hp hu hw hB hs ψ
    rw [ψ.harmonic_swap hq] at h
    have hpos : 0 < (4:ℝ)*M.quarterIntegral/M.m :=
      div_pos (mul_pos (by norm_num) M.cosPower_pos) M.mass
    exact (smul_eq_zero.mp h).resolve_left hpos.ne'
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero (polarPower_local hq)
    (fun g h1 h2 => he ⟨g,h1,h2⟩)
  apply Lp.ext
  filter_upwards [h] with x hx
  simp [(M.polarPower_zero _).mp hx]

theorem LongComparison.wave_zero (hc : M.LongComparison u w)
    (hp : M.p ≤ M.pc) (hu : M.EnergySolution u) (hw : M.Linear (1/2) w) :
    EqOn w 0 forwardTime := by
  obtain ⟨B,hB,hs⟩ := hw.constant_spectral le_rfl
  have he := hc.amp_zero hp hu hw hB hs
  subst B
  exact fun t ht => (hs _ ht).unique_data (M.spectral_zero ht)

end Model
end FLRW
