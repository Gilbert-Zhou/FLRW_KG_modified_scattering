import FLRW.Flow.OscillatoryDerivative

/-! Size bounds uniform in the fast phase, including z = 0. -/
noncomputable section
open Real Filter Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d)

def oscillatoryConst := |M.lam| / M.m + |M.κ|

theorem oscillatoryConst_pos : 0 < M.oscillatoryConst :=
  add_pos (div_pos (abs_pos.mpr M.coupling) M.mass) (abs_pos.mpr M.κ_ne_zero)

theorem coupling_norm : ‖-Complex.I * M.lam / M.m‖ = |M.lam| / M.m := by
  rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos M.mass]

theorem resonant_norm (z : ℂ) : ‖M.resonantField z‖ = |M.κ| * ‖z‖ ^ M.p := by
  rw [resonantField,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,M.polarPower_norm]

theorem forcing_norm (z : ℂ) (t : ℝ) : ‖M.forcingPhase t z‖ ≤ |M.lam| / M.m * ‖z‖ ^ M.p := by
  rw [forcingPhase,norm_mul,M.coupling_norm]
  exact mul_le_mul_of_nonneg_left (M.firstHarmonic_norm _ _) (div_nonneg (abs_nonneg _) M.mass.le)

theorem oscillatory_norm (z : ℂ) (t : ℝ) :
    ‖M.oscillatory z t‖ ≤ M.oscillatoryConst * ‖z‖ ^ M.p := by
  rw [oscillatoryConst,add_mul,← M.resonant_norm]
  exact (norm_sub_le _ _).trans (add_le_add (M.forcing_norm z t) le_rfl)

theorem forcingD_norm (z : ℂ) (t : ℝ) :
    ‖M.forcingD z t‖ ≤ |M.lam| / M.m * (M.p * ‖z‖ ^ M.k) := by
  have hk := M.k_pos
  have hp := M.p_pos
  refine (M.forcingD z t).opNorm_le_bound (mul_nonneg (div_nonneg (abs_nonneg _) M.mass.le)
    (by positivity)) ?_
  intro w
  simp only [forcingD,smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    smul_eq_mul,norm_mul,M.coupling_norm,phasor_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_pos hp,abs_of_nonneg (by positivity : 0 ≤ |massObservation t z|^M.k),
    mul_assoc (|M.lam| / M.m)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (abs_nonneg _) M.mass.le)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) (massObservation_le t z) hk.le) hp.le)
    (massObservation_le t w) (abs_nonneg _) (by positivity)

theorem oscillatoryD_norm (z : ℂ) (t : ℝ) :
    ‖M.oscillatoryD z t‖ ≤ M.oscillatoryConst * (M.p * ‖z‖ ^ M.k) := by
  rw [oscillatoryD,oscillatoryConst,add_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add (M.forcingD_norm z t) ?_
  rw [norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (M.powerD_norm z) (abs_nonneg _)

end FLRW.Model
