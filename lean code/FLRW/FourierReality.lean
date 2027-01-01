import FLRW.Sobolev

/-! Reflection and conjugation on the normalized L² Fourier side. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate SchwartzMap
open PDE.Analysis.Fourier
namespace FLRW
variable {d : ℕ}

def reflect : CField d →ₗᵢ[ℂ] CField d :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg volume)

def conjugation : CField d →L[ℝ] CField d :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

theorem reflect_ae (f : CField d) :
    ∀ᵐ ξ ∂volume, reflect f ξ = f (-ξ) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

theorem ae_neg {P : Space d → Prop} (h : ∀ᵐ ξ ∂volume, P ξ) :
    ∀ᵐ ξ ∂volume, P (-ξ) :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h

theorem conjugation_ae (f : CField d) :
    ∀ᵐ ξ ∂volume, conjugation f ξ = conj (f ξ) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f

theorem conj_integral (f : Space d → ℂ) (hf : Integrable f) (ξ : Space d) :
    unitaryFourierIntegral (fun x => conj (f x)) ξ = conj (unitaryFourierIntegral f (-ξ)) := by
  have h : Integrable ((fun x => conj (f x))) := by
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  unfold unitaryFourierIntegral
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,← integral_conj,
    smul_eq_mul,inner_neg_right,← Complex.exp_conj,Complex.ofReal_neg,Complex.conj_I,
    neg_neg,mul_neg,neg_mul]

theorem FT_integral_ae {g : Space d → ℂ} (hg : Integrable g)
    (G : CField d) (hG : g =ᵐ[volume] G) : unitaryFourierIntegral g =ᵐ[volume] FT G :=
  unitaryFourierIntegral_eq_L2_ae hg G hG

theorem FT_conj_of_integrable (f : CField d) (hf : Integrable f) :
    FT (conjugation f) = conjugation (reflect (FT f)) := by
  have hg : Integrable (fun x => conj (f x)) := by
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have h1 := FT_integral_ae hg (conjugation f) ((conjugation_ae f).mono fun _ hx => hx.symm)
  have h2 := FT_integral_ae hf f .rfl
  apply Lp.ext
  filter_upwards [h1,ae_neg h2,conjugation_ae (reflect (FT f)),
    reflect_ae (FT f)] with ξ hξ hξ' hc' hr
  exact hξ.symm.trans <| (conj_integral f hf ξ).trans <|
    (congrArg (conj : ℂ → ℂ) (hξ'.trans hr.symm)).trans hc'.symm

theorem FT_conjugation (f : CField d) : FT (conjugation f) = conjugation (reflect (FT f)) := by
  let p : CField d → Prop := fun g => FT (conjugation g) = conjugation (reflect (FT g))
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq (FT.continuous.comp conjugation.continuous)
      (conjugation.continuous.comp (reflect.continuous.comp FT.continuous))
  intro g
  dsimp only [p,SchwartzMap.toLpCLM_apply]
  exact FT_conj_of_integrable _ (g.integrable.congr (g.coeFn_toLp 2).symm)

theorem FT_conjugation_ae (f : CField d) :
    ∀ᵐ ξ ∂volume, FT (conjugation f) ξ = conj (FT f (-ξ)) := by
  rw [FT_conjugation]
  filter_upwards [conjugation_ae (reflect (FT f)),reflect_ae (FT f)] with ξ hc hr
  rw [hc,hr]

@[simp] theorem conjugation_complexify (f : RField d) :
    conjugation (complexify f) = complexify f := by
  apply Lp.ext
  filter_upwards [conjugation_ae (complexify f),complexify_ae f] with x hc hf
  rw [hc,hf,Complex.conj_ofReal]

theorem complexify_of_conjugation {f : CField d} (h : conjugation f = f) :
    complexify (realPart f) = f := by
  apply Lp.ext
  have h' := conjugation_ae f
  rw [h] at h'
  filter_upwards [h',complexify_ae (realPart f),realPart_ae f] with x hx ha hb
  rw [ha,hb]
  apply Complex.ext
  · simp
  · have hh := congrArg Complex.im hx
    simp at hh ⊢
    linarith

def Hermitian (f : Space d → ℂ) : Prop := ∀ᵐ ξ ∂volume, conj (f (-ξ)) = f ξ

theorem hermitian_complexify (f : RField d) : Hermitian (FT (complexify f)) := by
  have h := FT_conjugation_ae (complexify f)
  rw [conjugation_complexify] at h
  exact h.mono fun _ he => he.symm

theorem of_hermitian (g : CField d) (hg : Hermitian g) :
    FT (complexify (realPart (FT.symm g))) = g := by
  have h : conjugation (FT.symm g) = FT.symm g := by
    apply FT.injective
    have he := FT_conjugation_ae (FT.symm g)
    rw [FT.apply_symm_apply] at he ⊢
    apply Lp.ext
    filter_upwards [he,hg] with ξ hξ hξ'
    exact hξ.trans hξ'
  rw [complexify_of_conjugation h,FT.apply_symm_apply]

end FLRW
