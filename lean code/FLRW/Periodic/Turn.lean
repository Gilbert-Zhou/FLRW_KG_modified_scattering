import FLRW.Periodic.Spin

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

namespace Periodic
def spinRate (s a : ℝ) : Der := ((a:ℂ) * Complex.I) • spin s

def turnRate (s a : ℝ) (D : Der) : Der :=
  (spinRate s a).comp (D.comp (spin (-s))) + (spin s).comp (D.comp (spinRate (-s) (-a)))

lemma spinRate_norm (s a : ℝ) : ‖spinRate s a‖ = |a| := by
  rw [spinRate,norm_smul,norm_mul,spin_norm,Complex.norm_I,mul_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs]

lemma turnRate_le (s a : ℝ) (D : Der) : ‖turnRate s a D‖ ≤ 2*|a| * ‖D‖ := by
  unfold turnRate
  refine (norm_add_le _ _).trans ((add_le_add ((spinRate s a).opNorm_comp_le _)
    ((spin s).opNorm_comp_le _)).trans ?_)
  rw [spinRate_norm,spin_norm,one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (D.opNorm_comp_le _) (abs_nonneg _))
    (D.opNorm_comp_le _)).trans_eq ?_
  rw [spin_norm,spinRate_norm,abs_neg]
  ring

lemma turn_deriv {u : ℝ → ℝ} {f : ℝ → Der} {F : Der} (hu : HasDerivAt u A t)
    (hf : HasDerivAt f F t) :
    HasDerivAt (fun x => turn (u x) (f x)) (turn (u t) F + turnRate (u t) A (f t)) t := by
  have h := (spin_deriv hu).clm_comp (hf.clm_comp (spin_deriv hu.neg))
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro z
  simp only [turn,turnRate,spinRate,Pi.neg_apply,add_apply,ContinuousLinearMap.comp_apply,map_add]
  abel

lemma turn_smul (s c : ℝ) (D : Der) : turn s (c • D) = c • turn s D := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [turn_apply,smul_apply,mul_smul_comm]

end Periodic
end FLRW
