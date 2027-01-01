import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
open ContinuousLinearMap
#check IsUnit.one_sub_of_norm_lt_one
#check Ring.mul_inverse_cancel
#check DifferentiableAt.inverse
#check ContinuousLinearMap.mul
#check ContinuousLinearMap.flip
#check HasDerivAt.clm_apply
#print axioms IsUnit.one_sub_of_norm_lt_one
#print axioms Ring.mul_inverse_cancel
#print axioms DifferentiableAt.inverse
#print axioms ContinuousLinearMap.mul
#print axioms ContinuousLinearMap.flip
#print axioms HasDerivAt.clm_apply
variable {E : Type} [NormedRing E] [CompleteSpace E] [NormedAlgebra ℝ E]
example (T : E →L[ℝ] E) (h : ‖T‖ < 1) :
    (1-T) * Ring.inverse (1-T) = 1 :=
  Ring.mul_inverse_cancel _ (IsUnit.one_sub_of_norm_lt_one h)
example {F : ℝ → E →L[ℝ] E} {t : ℝ} (h : DifferentiableAt ℝ F t)
    (hu : IsUnit (F t)) : DifferentiableAt ℝ (fun y => Ring.inverse (F y)) t :=
  h.inverse hu
