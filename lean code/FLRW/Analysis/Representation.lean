import FLRW.Analysis.Moment
import FLRW.Flow.Power
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Fourier inversion in the paper's normalization, pointwise representatives,
and essential supremum bounds. -/
noncomputable section
open Real MeasureTheory Set Topology Filter PDE.Analysis.Fourier
open scoped ENNReal FourierTransform
namespace FLRW
variable {d : ℕ} {s : ℝ} {f : CField d}

section Rep
variable {E : Type*} [NormedAddCommGroup E]
  {u : Lp E 2 (volume : Measure (Space d))} {v w : Space d → E} {C : ℝ}

theorem Rep.unique (hv : Rep u v) (hw : Rep u w) : v = w :=
  (hv.1.ae_eq_iff_eq volume hw.1).mp (hv.2.trans hw.2.symm)

theorem bounded_of_ae (h : ∀ᵐ x ∂volume, ‖u x‖ ≤ C) (hc : 0 ≤ C) :
    Bounded u ∧ supNorm u ≤ C := by
  have he : eLpNorm u ∞ volume ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
    exact eLpNormEssSup_le_of_ae_bound h
  exact ⟨memLp_top_of_bound (Lp.aestronglyMeasurable u) C h,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hc)⟩

theorem Rep.bounded (hv : Rep u v) (h : ∀ x, ‖v x‖ ≤ C) : Bounded u ∧ supNorm u ≤ C := by
  refine bounded_of_ae ?_ ((norm_nonneg _).trans (h 0))
  filter_upwards [hv.2] with x hx
  rw [← hx]
  exact h _

theorem Rep.norm_le (hv : Rep u v) (hu : Bounded u) (x : Space d) : ‖v x‖ ≤ supNorm u := by
  have he : (fun y => max (‖v y‖) (supNorm u)) =ᵐ[volume] fun _ => supNorm u := by
    filter_upwards [hu.ae_le,hv.2] with y hy h
    exact max_eq_right (by rw [h]; exact hy)
  have hh := (Continuous.ae_eq_iff_eq volume (hv.1.norm.max continuous_const) continuous_const).mp he
  exact max_eq_right_iff.mp (congrFun hh x)

end Rep

def representative (f : CField d) : Space d → ℂ := unitaryFourierInvIntegral (FT f)

theorem representative_ae (hf : Integrable ((FT f) : Space d → ℂ)) :
    representative f =ᵐ[volume] f := by
  have hi : representative f =ᵐ[volume] FT.symm (FT f) :=
    unitaryFourierInvIntegral_eq_L2_ae hf _ .rfl
  rwa [LinearIsometryEquiv.symm_apply_apply] at hi

theorem representative_eq (f : CField d) (x : Space d) :
    representative f x = unitaryFourierFactor (Space d) •
      𝓕 ((FT f) : Space d → ℂ) (-((2 * π)⁻¹ • x)) := by
  rw [representative,unitaryFourierInvIntegral_eq,Real.fourierInv_eq_fourier_neg]

theorem representative_zeroAtInfinity (f : CField d) (_hf : Integrable ((FT f) : Space d → ℂ)) :
    Tendsto (representative f) (cocompact (Space d)) (𝓝 0) := by
  let e : Space d ≃ₜ Space d := Homeomorph.smulOfNeZero (-(2 * π)⁻¹ : ℝ) (neg_ne_zero.mpr (by positivity))
  have ht : Tendsto e (cocompact _) (cocompact _) := le_of_eq e.map_cocompact
  have h : Tendsto (𝓕 ((FT f) : Space d → ℂ)) (cocompact _) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  have hz := (h.comp ht).const_smul (unitaryFourierFactor (Space d))
  rw [smul_zero] at hz
  refine hz.congr' (.of_forall fun x => ?_)
  rw [representative_eq,← neg_smul]
  rfl

theorem representative_rep (hf : Integrable ((FT f) : Space d → ℂ)) :
    Rep f (representative f) := by
  have hc : Continuous (𝓕 ((FT f) : Space d → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  refine ⟨?_,representative_ae hf⟩
  rw [show representative f = _ from funext (representative_eq f)]
  have hn : Continuous (fun x : Space d => -((2 * π)⁻¹ • x)) := by fun_prop
  exact (hc.comp hn).const_smul (unitaryFourierFactor (Space d))

theorem representative_bound (_hf : Integrable ((FT f) : Space d → ℂ)) (x : Space d) :
    ‖representative f x‖ ≤ unitaryFourierFactor (Space d) * ∫ ξ, ‖FT f ξ‖ := by
  rw [representative_eq,norm_smul,Real.norm_eq_abs,abs_of_pos unitaryFourierFactor_pos]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _)
    unitaryFourierFactor_pos.le

def embeddingConst (d : ℕ) (s : ℝ) := unitaryFourierFactor (Space d) * momentConst d s

theorem embeddingConst_nonneg (d : ℕ) (s : ℝ) : 0 ≤ embeddingConst d s :=
  mul_nonneg unitaryFourierFactor_pos.le (momentConst_nonneg _ _)

theorem InH.rep (hf : InH s 0 f) (hs : (d:ℝ)/2 < s) : Rep f (representative f) :=
  representative_rep (hf.fourier_L1 hs).1

theorem InH.bounded (hf : InH s 0 f) (hs : (d:ℝ)/2 < s) :
    Bounded f ∧ supNorm f ≤ embeddingConst d s * hNorm s 0 f := by
  obtain ⟨hi,hb⟩ := hf.fourier_L1 hs
  apply (hf.rep hs).bounded
  intro x
  rw [embeddingConst,mul_assoc]
  exact (representative_bound hi x).trans (mul_le_mul_of_nonneg_left hb
    unitaryFourierFactor_pos.le)

theorem InH.zeroAtInfinity (hf : InH s 0 f) (hs : (d:ℝ)/2 < s) :
    Tendsto (representative f) (cocompact (Space d)) (𝓝 0) :=
  representative_zeroAtInfinity f (hf.fourier_L1 hs).1

end FLRW
