import FLRW.WeakGradient
import FLRW.Quadratic
import FLRW.Embedding

/-! Real and complex L² gradients, with the exact Plancherel energy identity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace FLRW

variable {d : ℕ} {u : CField d} {G : Fin d → CField d} {s r : ℝ}

def gradSymbol (i : Fin d) (u : CField d) (ξ : Space d) := Complex.I * (ξ i : ℂ) * FT u ξ

theorem gradSymbol_norm (i : Fin d) (u : CField d) (ξ : Space d) :
    ‖gradSymbol i u ξ‖ = ‖ξ i‖ * ‖FT u ξ‖ := by
  simp only [gradSymbol,norm_mul,Complex.norm_I,Complex.norm_real,one_mul]

theorem gradSymbol_meas (i : Fin d) (u : CField d) :
    AEStronglyMeasurable (gradSymbol i u) volume := by
  have hi : Continuous (fun ξ : Space d => ξ i) := PiLp.continuous_apply _ _ i
  exact (continuous_const.mul (Complex.continuous_ofReal.comp hi)).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable _)

theorem gradSymbol_mem (hu : InH 1 0 u) (i : Fin d) :
    MemLp (gradSymbol i u) 2 volume := by
  apply MemLp.mono hu (gradSymbol_meas _ _)
  filter_upwards with ξ
  rw [gradSymbol_norm,weighted,weight_noLog,Real.rpow_one,norm_smul,Real.norm_eq_abs (bracket ξ),
    abs_of_pos (bracket_pos _)]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le ξ i).trans (norm_le_bracket ξ))
    (norm_nonneg _)

def gradient (hu : InH 1 0 u) (i : Fin d) : CField d :=
  FT.symm ((gradSymbol_mem hu i).toLp _)

theorem gradient_spec (hu : InH 1 0 u) : WeakGradient u (gradient hu) := by
  apply weakGradient_iff_fourier.mpr
  intro i
  rw [gradient,FT.apply_symm_apply]
  exact (gradSymbol_mem hu i).coeFn_toLp.symm

theorem WeakGradient.spec (h : WeakGradient u G) (i : Fin d) :
    FT (G i) =ᵐ[volume] gradSymbol i u := ((weakGradient_iff_fourier.mp h) i).symm

theorem WeakGradient.density (h : WeakGradient u G) :
    ∀ᵐ ξ ∂volume, hDensity 1 0 u ξ = ‖FT u ξ‖^2 + ∑ i, ‖FT (G i) ξ‖ ^ 2 := by
  have he : ∀ᵐ ξ ∂volume, ∀ i : Fin d, FT (G i) ξ = gradSymbol i u ξ :=
    ae_all_iff.mpr (fun i => h.spec i)
  filter_upwards [he] with ξ hξ
  rw [hDensity,weight_noLog,Real.rpow_one,bracket_sq,add_mul,one_mul,EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  simp only [hξ,gradSymbol_norm,mul_pow]

theorem lp_sq_integrable (w : CField d) : Integrable (fun ξ => ‖w ξ‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)

theorem WeakGradient.inH (h : WeakGradient u G) : InH 1 0 u := by
  apply inH_iff_density.mpr
  exact ((lp_sq_integrable (FT u)).add (integrable_finsetSum _ fun i _ =>
    lp_sq_integrable (FT (G i)))).congr (Filter.EventuallyEq.symm h.density)

theorem inH_one_iff : InH 1 0 u ↔ ∃ G, WeakGradient u G :=
  ⟨fun h => ⟨_,gradient_spec h⟩,fun ⟨_,h⟩ => h.inH⟩

theorem WeakGradient.energy (h : WeakGradient u G) :
    hNorm 1 0 u ^ 2 = ‖u‖ ^ 2 + gradNorm G ^ 2 := by
  have hi (i : Fin d) (_ : i ∈ Finset.univ) := lp_sq_integrable (FT (G i))
  rw [hNorm_sq h.inH,integral_congr_ae h.density,integral_add (lp_sq_integrable _)
    (integrable_finsetSum _ hi),integral_finsetSum _ hi,gradNorm,Real.sq_sqrt (by positivity)]
  simp only [← lp_two_sq,FT.norm_map]

theorem WeakGradient.real {f : RField d} (h : WeakGradient (complexify f) G) (i : Fin d) :
    complexify (realPart (G i)) = G i := by
  have hs := h.spec i
  have hr : Hermitian (FT (G i)) := by
    filter_upwards [hs,ae_neg hs,hermitian_complexify f] with ξ hξ hξ' hf
    simp only [hξ,hξ',gradSymbol,PiLp.neg_apply,Complex.ofReal_neg,map_mul,
      Complex.conj_I,map_neg,Complex.conj_ofReal,hf,neg_mul_neg]
  have he := of_hermitian (FT (G i)) hr
  rw [FT.symm_apply_apply] at he
  exact FT.injective he

theorem WeakGradient.derivative_bound (h : WeakGradient u G) (hu : InH (s+1) r u)
    (i : Fin d) : HBound s r (G i) (hNorm (s+1) r u) := by
  rw [← one_mul (hNorm _ _ _)]
  apply hBound_of_fourier hu zero_le_one
  filter_upwards [h.spec i] with ξ hξ
  have he : weight (s+1) r ξ = weight s r ξ * bracket ξ := by
    simpa only [add_zero,weight_noLog,Real.rpow_one] using weight_add s r 1 0 ξ
  rw [hξ,gradSymbol_norm,one_mul,he,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le ξ i).trans (norm_le_bracket ξ))
      (norm_nonneg _)) (weight_pos _ _ _).le

end FLRW
