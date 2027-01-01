import FLRW.Radial.Jet
import Mathlib.Analysis.InnerProductSpace.NormPow

/-! The pure modulus power occurring in (1.12). -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
open Radial Taylor
variable {d : ℕ} (M : Model d) {A : ℝ}

def magnitude (z : ℂ) : ℂ := ↑(‖z‖^M.p)
def magnitudeD (z : ℂ) : Der :=
  Complex.ofRealCLM.comp ((M.p * ‖z‖^(M.p-2)) • innerSL ℝ z)

lemma magnitude_deriv (z : ℂ) : HasFDerivAt M.magnitude (M.magnitudeD z) z :=
  Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_norm_rpow z M.power)

lemma magnitude_smooth : SmoothAway M.magnitude := by
  intro z hz
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (norm_pow_smooth M.p z hz)

lemma magnitudeD_smooth : SmoothAway M.magnitudeD := by
  rw [show M.magnitudeD = fderiv ℝ M.magnitude from funext fun z => (M.magnitude_deriv z).fderiv.symm]
  exact M.magnitude_smooth.next

lemma magnitudeD_norm (z : ℂ) : ‖M.magnitudeD z‖ ≤ M.p * ‖z‖^M.k := by
  have hn : ‖(M.p * ‖z‖^(M.p-2)) • innerSL ℝ z‖ = M.p * ‖z‖^M.k := by
    rw [← (hasFDerivAt_norm_rpow z M.power).fderiv,norm_fderiv_norm_id_rpow z M.power]
    rfl
  rw [← hn]
  refine (M.magnitudeD z).opNorm_le_bound (norm_nonneg _) (fun w => ?_)
  rw [magnitudeD,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_real]
  exact ContinuousLinearMap.le_opNorm _ _

lemma magnitudeD_hom : Radial.Homogeneous M.k M.magnitudeD := by
  intro A ha z
  apply ContinuousLinearMap.ext
  intro x
  simp only [magnitudeD,ContinuousLinearMap.comp_apply,smul_apply,innerSL_apply_apply,
    Complex.ofRealCLM_apply,smul_eq_mul,real_inner_smul_left,
    norm_smul,Real.norm_of_nonneg ha.le,mul_rpow ha.le (norm_nonneg z)]
  rw [Complex.real_smul,← Complex.ofReal_mul]
  have he : A^(M.p-2) * A = A^M.k := by
    rw [← rpow_add_one ha.ne',show M.p-2+1 = M.k by unfold k; ring]
  apply congrArg Complex.ofReal
  linear_combination M.p * ‖z‖^(M.p-2) * inner ℝ z x * he

lemma magnitude_dilate (ha : 0 < A) (z : ℂ) :
    M.magnitude (A • z) = (A * A^M.k) • M.magnitude z := by
  have he : A * A^M.k = A^M.p := by
    rw [mul_comm,← rpow_add_one ha.ne',show M.k+1 = M.p by unfold k; ring]
  rw [magnitude,magnitude,norm_smul,Real.norm_of_nonneg ha.le,
    mul_rpow ha.le (norm_nonneg _),Complex.real_smul,he,Complex.ofReal_mul]

end FLRW.Model
