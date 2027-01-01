import FLRW.Flow.PhaseBounds

/-! Real differentiation of H(φ,z) and its centered part. -/
noncomputable section
open Real Filter Topology
namespace FLRW

def massObservation (t : ℝ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (phasor t • ContinuousLinearMap.id ℝ ℂ)

theorem massObservation_apply (t : ℝ) (z : ℂ) :
    massObservation t z = (phasor t * z).re := rfl

theorem massObservation_le (t : ℝ) (z : ℂ) : |massObservation t z| ≤ ‖z‖ :=
  (Complex.abs_re_le_norm (phasor t * z)).trans_eq (by rw [norm_mul,phasor_norm,one_mul])

theorem massObservation_cont : Continuous massObservation := by
  have h : Continuous (fun t => phasor t • ContinuousLinearMap.id ℝ ℂ) :=
    phasor_cont.smul continuous_const
  exact h.const_clm_comp Complex.reCLM

namespace Model
variable {d : ℕ} (M : Model d)

def forcingD (z : ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  (-Complex.I * M.lam / M.m) • phasor (-t) •
    Complex.ofRealCLM.comp ((M.p * |massObservation t z| ^ M.k) • massObservation t)

def oscillatory (z : ℂ) (t : ℝ) := M.forcingPhase t z - M.resonantField z

def oscillatoryD (z : ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  M.forcingD z t - (-Complex.I * M.κ) • M.powerD z

theorem forcing_deriv (z : ℂ) (t : ℝ) :
    HasFDerivAt (M.forcingPhase t) (M.forcingD z t) z := by
  have hd := (M.N_deriv (massObservation t z)).comp_hasFDerivAt z (massObservation t).hasFDerivAt
  exact ((Complex.ofRealCLM.hasFDerivAt.comp z hd).const_mul
    (phasor (-t))).const_mul (-Complex.I * M.lam / M.m)

theorem oscillatory_deriv (z : ℂ) (t : ℝ) :
    HasFDerivAt (fun w => M.oscillatory w t) (M.oscillatoryD z t) z :=
  (M.forcing_deriv z t).sub ((M.polarPower_deriv z).const_mul (-Complex.I * M.κ))

theorem forcingD_cont : Continuous (Function.uncurry M.forcingD) := by
  have h := massObservation_cont.comp (continuous_snd (X := ℂ) (Y := ℝ))
  have h1 : Continuous (fun p : ℂ × ℝ => |massObservation p.2 p.1| ^ M.k) :=
    (h.clm_apply continuous_fst).abs.rpow_const (fun _ => Or.inr M.k_pos.le)
  have h2 : Continuous (fun p : ℂ × ℝ =>
      (M.p * |massObservation p.2 p.1| ^ M.k) • massObservation p.2) :=
    (continuous_const.mul h1).smul h
  have h3 := h2.const_clm_comp Complex.ofRealCLM
  have h4 : Continuous (fun p : ℂ × ℝ => phasor (-p.2)) := phasor_cont.comp continuous_snd.neg
  unfold Function.uncurry forcingD
  fun_prop

theorem oscillatory_cont : Continuous (Function.uncurry M.oscillatory) := by
  have h := M.firstHarmonic_joint
  have h' := M.polarPower_cont
  unfold Function.uncurry at h ⊢
  unfold oscillatory forcingPhase resonantField
  fun_prop

theorem oscillatoryD_cont : Continuous (Function.uncurry M.oscillatoryD) := by
  have h := M.forcingD_cont
  have h' := M.powerD_cont
  unfold Function.uncurry at h ⊢
  unfold oscillatoryD
  fun_prop

end Model
end FLRW
