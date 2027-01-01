import FLRW.Periodic.Lift

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

namespace Periodic

def spin (s : ℝ) : Der := phasor s • ContinuousLinearMap.id ℝ ℂ

lemma spin_apply (s : ℝ) (z : ℂ) : spin s z = phasor s * z := rfl

@[simp] lemma spin_norm (s : ℝ) : ‖spin s‖ = 1 := by
  rw [spin,norm_smul,phasor_norm,ContinuousLinearMap.norm_id,one_mul]

lemma spin_cont : Continuous spin := phasor_cont.smul continuous_const

lemma spin_cancel (t : ℝ) (z : ℂ) : spin t (spin (-t) z) = z := by
  rw [spin_apply,spin_apply,← mul_assoc,← phasor_add,add_neg_cancel]
  simp [phasor]

lemma spin_deriv {u : ℝ → ℝ} (h : HasDerivAt u A t) :
    HasDerivAt (fun x => spin (u x)) (((A:ℂ) * Complex.I) • spin (u t)) t := by
  have ht := ((h.ofReal_comp.mul_const Complex.I).cexp).smul_const (ContinuousLinearMap.id ℝ ℂ)
  unfold spin phasor
  rw [smul_smul,mul_comm ((A:ℂ) * Complex.I)]
  exact ht

def turn (s : ℝ) (D : Der) := (spin s).comp (D.comp (spin (-s)))

lemma turn_apply (s : ℝ) (D : Der) (z : ℂ) :
    turn s D z = phasor s * D (phasor (-s) * z) := rfl

lemma turn_le (s : ℝ) (D : Der) : ‖turn s D‖ ≤ ‖D‖ := by
  refine ((spin s).opNorm_comp_le _).trans ?_
  rw [spin_norm,one_mul]
  exact (D.opNorm_comp_le _).trans_eq (by rw [spin_norm,mul_one])

lemma turn_sub (s : ℝ) (D E : Der) : turn s (D-E) = turn s D - turn s E := by
  apply ContinuousLinearMap.ext
  intro z
  rw [sub_apply,turn_apply,turn_apply,turn_apply,sub_apply,mul_sub]

lemma turn_cont : Continuous (Function.uncurry turn) := by
  exact (spin_cont.comp continuous_fst).clm_comp
    (continuous_snd.clm_comp (spin_cont.comp continuous_fst.neg))

end Periodic
end FLRW
