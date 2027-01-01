import FLRW.Flow.Radial

/-! Real Fréchet derivatives at the origin and away from it. -/
noncomputable section
open Real Filter Topology
namespace FLRW

theorem hasFDerivAt_mul_origin {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    HasFDerivAt (fun z => z * g z) (g 0 • ContinuousLinearMap.id ℝ ℂ) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  have h := tendsto_iff_norm_sub_tendsto_zero.mp hg.tendsto
  refine h.congr' (Eventually.of_forall fun z => ?_)
  simp only [zero_mul,sub_zero,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
  rw [mul_comm (g 0),← mul_sub,norm_mul]
  by_cases hz : z = 0
  · simp [hz]
  rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]

namespace Model
variable {d : ℕ} (M : Model d)

def powerD (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (‖z‖ ^ M.k) • ContinuousLinearMap.id ℝ ℂ + M.shear z

def phaseD (t : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  phasor (-M.κ*t*‖z‖^M.k) •
    (ContinuousLinearMap.id ℝ ℂ + (↑(-M.κ*t) * Complex.I) • M.shear z)

theorem powerD_cont : Continuous M.powerD :=
  ((continuous_id.norm.rpow_const (fun _ => Or.inr M.k_pos.le)).smul continuous_const).add
    M.shear_cont

theorem phaseD_cont (t : ℝ) : Continuous (M.phaseD t) :=
  by
    have h₁ : Continuous (fun z : ℂ => phasor (-M.κ*t*‖z‖^M.k)) :=
      phasor_cont.comp (continuous_const.mul
        (continuous_id.norm.rpow_const (fun _ => Or.inr M.k_pos.le)))
    have h₂ := M.shear_cont
    unfold phaseD
    fun_prop

theorem polarPower_deriv (z : ℂ) : HasFDerivAt M.polarPower (M.powerD z) z := by
  by_cases hz : z = 0
  · subst z
    have h : Continuous (fun x : ℂ => ((‖x‖ ^ M.k : ℝ):ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_id.norm.rpow_const (fun _ => Or.inr M.k_pos.le))
    have hd := hasFDerivAt_mul_origin (h.continuousAt (x := 0))
    convert hd using 1
    · funext w
      rw [polarPower,Complex.real_smul,mul_comm]
    · apply ContinuousLinearMap.ext
      intro w
      simp [powerD,Complex.real_smul]
  exact (M.hasFDerivAt_norm_k hz).smul (hasFDerivAt_id (𝕜 := ℝ) z)

theorem phase_real_deriv (t : ℝ) (z : ℂ) :
    HasFDerivAt (phase M.κ M.k t) (M.phaseD t z) z := by
  by_cases hz : z = 0
  · subst z
    have h : Continuous (fun x : ℂ => phasor (-M.κ*t*‖x‖^M.k)) :=
      phasor_cont.comp (continuous_const.mul
        (continuous_id.norm.rpow_const (fun _ => Or.inr M.k_pos.le)))
    have he : M.phaseD t 0 = phasor (-M.κ*t*‖(0:ℂ)‖^M.k) • ContinuousLinearMap.id ℝ ℂ := by
      apply ContinuousLinearMap.ext
      intro w
      simp [phaseD]
    rw [he]
    exact hasFDerivAt_mul_origin (h.continuousAt (x := 0))
  have hr := (M.hasFDerivAt_norm_k hz).const_mul (-M.κ*t)
  have he := (((Complex.ofRealCLM.hasFDerivAt.comp z hr).mul_const Complex.I).cexp)
  have hf := (hasFDerivAt_id (𝕜 := ℝ) z).mul he
  convert hf using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  simp only [phaseD,smul_apply,add_apply,ContinuousLinearMap.id_apply,id_eq,smul_eq_mul,
    shear,ContinuousLinearMap.smulRight_apply,Complex.real_smul,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,Function.comp_apply,phasor]
  push_cast
  ring

end Model
end FLRW
