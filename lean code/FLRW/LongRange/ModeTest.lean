import FLRW.LongRange.Modes

/-! The divergence argument vanishes against each mass mode. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {u w : Path d} {B : CField d}
  {a b : ℝ → ℝ}

theorem massBound (h : Continuous a) (hp : Function.Periodic a M.massPeriod) : LateBound a := by
  obtain ⟨C,hC⟩ := periodic_bound M.massPeriod_pos h hp
  exact LateBound.of_le hC

theorem LongComparison.mode_zero (hc : M.LongComparison u w)
    (hp : M.p ≤ M.pc) (hu : M.EnergySolution u) (hw : M.Linear (1/2) w)
    (hB : InH (1/2) 0 B) (hs : ∀ t ≥ (0:ℝ), M.Spectral t B (w t)) (ψ : Probe d)
    (ha : ∀ t, HasDerivAt a (b t) t) (hb : ∀ t, HasDerivAt b (-(M.m^2) * a t) t)
    (hper : Function.Periodic a M.massPeriod) (hb' : LateBound b) :
    (∫ t in (0:ℝ)..M.massPeriod, a t * ψ.nonlinear M (M.C₀ t B)) = 0 := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt
  have hq := hB.sobolev M.testExponent_two (M.testExponent_loss hp)
  have cp : Continuous (fun t => a t * (M.lam * ψ.nonlinear M (M.C₀ t B))) :=
    ca.mul (continuous_const.mul (free_test_continuous hq ψ))
  have per : Function.Periodic (fun t => a t * (M.lam * ψ.nonlinear M (M.C₀ t B))) M.massPeriod := by
    intro t
    dsimp only
    rw [hper t]
    have he : M.C₀ (t+M.massPeriod) B = M.C₀ t B := M.free_periodic B t
    rw [he]
  have la := massBound ca hper
  have hd : ∀ᶠ t in atTop, HasDerivAt (ψ.wronskian u a b) (ψ.pairedRate M u a t) t := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ψ.pairingDerivative hu hp ht (ha t) (hb t)
  have he := periodicWeightedMean M.massPeriod_pos cp per M.β_pos (M.β_le_one_iff.mpr hp)
    (ψ.wronskian_bound hu hw hc la hb') hd (ψ.pairingLimit hp hu hw hc hB hs la)
  apply (mul_eq_zero.mp (show M.lam *
    (∫ t in (0:ℝ)..M.massPeriod, a t * ψ.nonlinear M (M.C₀ t B)) = 0 from ?_)).resolve_left M.coupling
  rw [← intervalIntegral.integral_const_mul]
  simpa only [Pi.mul_apply,mul_left_comm M.lam] using he

theorem LongComparison.both_modes (hc : M.LongComparison u w)
    (hp : M.p ≤ M.pc) (hu : M.EnergySolution u) (hw : M.Linear (1/2) w)
    (hB : InH (1/2) 0 B) (hs : ∀ t ≥ (0:ℝ), M.Spectral t B (w t)) (ψ : Probe d) :
    (∫ t in (0:ℝ)..M.massPeriod, M.massCos t * ψ.nonlinear M (M.C₀ t B)) = 0 ∧
    (∫ t in (0:ℝ)..M.massPeriod, M.massSin t * ψ.nonlinear M (M.C₀ t B)) = 0 := by
  have hm : LateBound (fun _ : ℝ => M.m) := LateBound.of_le (C := ‖M.m‖) (fun _ => le_rfl)
  constructor
  · apply hc.mode_zero hp hu hw hB hs ψ (b := fun t => -M.m * M.massSin t) M.massCos_deriv
      _ M.massCos_periodic (hm.neg.mul (massBound M.massSin_cont M.massSin_periodic))
    intro t
    convert (M.massSin_deriv t).const_mul (-M.m) using 1
    ring
  · apply hc.mode_zero hp hu hw hB hs ψ (b := fun t => M.m * M.massCos t) M.massSin_deriv
      _ M.massSin_periodic (hm.mul (massBound M.massCos_cont M.massCos_periodic))
    intro t
    convert (M.massCos_deriv t).const_mul M.m using 1
    ring

end FLRW.Model
