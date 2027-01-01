import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Complex.Basic
#check hasFDerivAt_norm_rpow
#check norm_fderiv_norm_id_rpow
#print axioms hasFDerivAt_norm_rpow
#print axioms norm_fderiv_norm_id_rpow
example (z : ℂ) {p : ℝ} (hp : 1 < p) :
    HasFDerivAt (fun z : ℂ => ((‖z‖^p : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((p * ‖z‖^(p-2)) • innerSL ℝ z)) z :=
  Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_norm_rpow z hp)
example (z : ℂ) {p : ℝ} (hp : 1 < p) :
    ‖(p * ‖z‖^(p-2)) • innerSL ℝ z‖ = p * ‖z‖^(p-1) := by
  rw [← (hasFDerivAt_norm_rpow z hp).fderiv,norm_fderiv_norm_id_rpow z hp]
