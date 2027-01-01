import FLRW.Periodic.Primitive

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

open scoped ComplexConjugate
open Complex (I)
namespace Periodic

def antiTwice : Der →L[ℝ] ℂ :=
  ContinuousLinearMap.apply ℝ ℂ (1:ℂ) + I • ContinuousLinearMap.apply ℝ ℂ I

lemma antiTwice_apply (D : Der) : antiTwice D = D 1 + I * D I := rfl

lemma antiTwice_bound (D : Der) : ‖antiTwice D‖ ≤ 2*‖D‖ := by
  rw [antiTwice_apply,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using D.le_opNorm (1:ℂ)
  · rw [norm_mul,Complex.norm_I,one_mul]
    simpa using D.le_opNorm I

lemma observation_anti (t : ℝ) :
    (massObservation t 1 : ℂ) + I * ↑(massObservation t I) = phasor (-t) := by
  rw [massObservation_apply,massObservation_apply,mul_one,phasor_eq,phasor_eq]
  simp
  ring

end Periodic
namespace Model
open Periodic
variable (M : Model d)

def pickAnti : Der →L[ℝ] ℂ :=
  (I * (M.m:ℂ) / (M.lam:ℂ)) • antiTwice

lemma pickAnti_force (z : ℂ) (t : ℝ) :
    M.pickAnti (M.forcingD z t) =
      phasor (-2*t) * ↑(M.p * |massObservation t z|^M.k) := by
  have hm : (M.m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.mass.ne'
  have hl : (M.lam:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.coupling
  rw [pickAnti,smul_apply,smul_eq_mul,antiTwice_apply,show -2*t = -t + -t by ring,
    phasor_add]
  simp only [forcingD,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,
    Complex.ofRealCLM_apply,Complex.ofReal_mul]
  have hq : I * (M.m:ℂ) / (M.lam:ℂ) * (-I * ↑M.lam / ↑M.m) = 1 := by
    field_simp
    linear_combination -Complex.I_sq
  set a := I * (M.m:ℂ) / (M.lam:ℂ)
  set b := -I * (M.lam:ℂ) / (M.m:ℂ)
  set c := (M.p:ℂ) * ↑(|massObservation t z| ^ M.k)
  calc
    _ = a*b*phasor (-t)*c*(↑(massObservation t 1) + I*↑(massObservation t I)) := by ring
    _ = _ := by rw [hq,observation_anti]; ring

end Model
end FLRW
