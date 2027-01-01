import FLRW.Quadratic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open FLRW MeasureTheory Set Filter Topology PDE.Analysis.Fourier
open scoped FourierTransform
#check unitaryFourierInvIntegral_eq_L2_ae
#check unitaryFourierInvIntegral_eq
#check unitaryFourierFactor_pos
#check tendsto_integral_exp_inner_smul_cocompact
#check integrable_rpow_neg_one_add_norm_sq
#check Complex.norm_exp_I_mul_ofReal_sub_one_le
#print axioms unitaryFourierInvIntegral_eq_L2_ae
#print axioms unitaryFourierInvIntegral_eq
#print axioms unitaryFourierFactor_pos
#print axioms tendsto_integral_exp_inner_smul_cocompact
#print axioms integrable_rpow_neg_one_add_norm_sq
#print axioms Complex.norm_exp_I_mul_ofReal_sub_one_le

example {d : ℕ} (f : CField d) (h : Integrable ((FT f) : Space d → ℂ)) :
    unitaryFourierInvIntegral (FT f) =ᵐ[volume] f := by
  have hi : unitaryFourierInvIntegral (FT f) =ᵐ[volume] FT.symm (FT f) :=
    unitaryFourierInvIntegral_eq_L2_ae h (FT f) .rfl
  rwa [LinearIsometryEquiv.symm_apply_apply] at hi

example {d : ℕ} (f : Space d → ℂ) :
    Tendsto (𝓕 f) (cocompact (Space d)) (𝓝 0) :=
  tendsto_integral_exp_inner_smul_cocompact f
