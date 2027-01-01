import FLRW.LongRange.HarmonicTest

/-! Local integrability of the averaged vector and an integrable majorant
for the joint Fubini argument. The exponent p may be below two. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {M : Model d} {B : CField d} {C : ℝ}

theorem Model.carrier_growth (M : Model d) (z : ℂ) :
    ‖z‖ ^ M.p ≤ 1 + ‖z‖ ^ M.testExponent := by
  simpa only [M.abs_N,abs_of_nonneg (norm_nonneg _)] using
    M.N_growth ‖z‖ M.testExponent_p

theorem Model.polarPower_local (h : QBound M.testExponent B C) :
    LocallyIntegrable (fun x => M.polarPower (B x)) volume := by
  have h₁ : LocallyIntegrable (fun _ : Space d => (1:ℝ)) volume :=
    continuous_const.locallyIntegrable
  have h₂ := (h.integral M.testExponent_pos).1.locallyIntegrable
  refine (h₁.add h₂).mono (M.polarPower_cont.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable B)) ?_
  filter_upwards with x
  rw [M.polarPower_norm,Pi.add_apply,Real.norm_eq_abs]
  exact (M.carrier_growth (B x)).trans (le_abs_self _)

def testTime (M : Model d) : Measure ℝ := volume.restrict (Ioc 0 M.massPeriod)
instance testTime_finite (M : Model d) : IsFiniteMeasure (testTime M) := by
  unfold testTime
  infer_instance

theorem Probe.harmonic_integrable (ψ : Probe d) (h : QBound M.testExponent B C) :
    Integrable (Function.uncurry (fun (t : ℝ) (x : Space d) =>
      ψ.val x • M.firstHarmonic (B x) (M.m*t))) ((testTime M).prod volume) := by
  have h₁ := (h.integral M.testExponent_pos).1
  have hi := (ψ.abs_integrable.add (h₁.const_mul ψ.bound)).comp_snd (testTime M)
  apply hi.mono'
  · have hB : AEStronglyMeasurable (fun z : ST d => B z.2) ((testTime M).prod volume) :=
      (Lp.aestronglyMeasurable B).comp_snd
    have ht : AEStronglyMeasurable (fun z : ST d => M.m * z.1) ((testTime M).prod volume) :=
      (continuous_const.mul continuous_fst).aestronglyMeasurable
    have hψ : AEStronglyMeasurable (fun z : ST d => ψ.val z.2) ((testTime M).prod volume) :=
      (ψ.smooth.continuous.comp continuous_snd).aestronglyMeasurable
    have hh := M.firstHarmonic_joint.comp_aestronglyMeasurable (hB.prodMk ht)
    have hhm := hψ.fun_smul hh
    unfold Function.uncurry
    simp only [Function.uncurry,Function.comp_def] at hhm
    exact hhm
  · filter_upwards with z
    simp only [Function.uncurry,Pi.add_apply,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left
      ((M.firstHarmonic_norm (B z.2) (M.m*z.1)).trans (M.carrier_growth _))
      (abs_nonneg _)).trans ?_
    rw [mul_add,mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ψ.abs_le _) (by positivity))

end FLRW
