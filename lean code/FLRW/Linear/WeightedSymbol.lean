import FLRW.Linear.Graph
import FLRW.Linear.ErrorScale

/-! Transfer of pointwise symbol bounds to arbitrary logarithmic Sobolev weights. -/
noncomputable section
open MeasureTheory Real
namespace FLRW

variable {d : ℕ} {s r b a L : ℝ} {w f : CField d}

theorem ampPair_complexify (u : RField d) :
    ∀ᵐ ξ ∂volume, ampPair (complexify u) ξ = (FT (complexify u) ξ,0) := by
  have hi : imagPart (complexify u) = 0 := by
    apply Lp.ext
    filter_upwards [imagPart_ae (complexify u),complexify_ae u] with x h1 h2
    simp [h1,h2]
  filter_upwards with ξ
  simp [ampPair,unpack,hi,freqPair]

theorem quad_amp_complexify (u : RField d) :
    ∀ᵐ ξ ∂volume, quad (ampPair (complexify u) ξ) = ‖FT (complexify u) ξ‖ ^ 2 := by
  filter_upwards [ampPair_complexify u] with ξ hu
  simp [hu,quad]

theorem quad_force (F : RField d) :
    ∀ᵐ ξ ∂volume, quad (freqPair (0,F) ξ) = quad (ampPair (complexify F) ξ) := by
  filter_upwards [quad_amp_complexify F] with ξ h
  rw [h]
  simp [freqPair,quad]

theorem hBound_of_pairDensity (hw : InH s r w) (hL : 0 ≤ L)
    (h : ∀ᵐ ξ ∂volume, pairDensity b r (unpack f) ξ ≤ L ^ 2 * pairDensity s r (unpack w) ξ) :
    HBound b r f (L * hNorm s r w) := by
  have hi := hw.pair_integrable.const_mul (L^2)
  have hf : InH b r f := by
    apply inH_of_pair_integrable
    apply hi.mono' (pairDensity_meas _ _ _)
    filter_upwards [h] with ξ hξ
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ pairDensity b r (unpack f) ξ from
      mul_nonneg (sq_nonneg _) (quad_nonneg _))]
    exact hξ
  refine ⟨hf,le_of_sq_le_sq ?_ (mul_nonneg hL (hNorm_nonneg _ _ _))⟩
  rw [mul_pow,← hw.pair_energy,← hf.pair_energy,← integral_const_mul]
  exact integral_mono_ae hf.pair_integrable hi h

theorem hBound_of_quad (hw : InH (b+a) r w) (hL : 0 ≤ L)
    (h : ∀ᵐ ξ ∂volume, quad (ampPair f ξ) ≤ (L * bracket ξ ^ a) ^ 2 * quad (ampPair w ξ)) :
    HBound b r f (L * hNorm (b+a) r w) := by
  apply hBound_of_pairDensity hw hL
  filter_upwards [h] with ξ hξ
  have he : weight (b+a) r ξ = weight b r ξ * bracket ξ ^ a := by
    simpa only [add_zero,weight_noLog] using weight_add b r a 0 ξ
  refine (mul_le_mul_of_nonneg_left hξ (sq_nonneg (weight b r ξ))).trans_eq ?_
  rw [pairDensity,he,ampPair]
  ring

theorem Model.scale_pow {M : Model d} {t : ℝ} (ht : 0 ≤ t) (ξ : Space d) (a : ℝ) :
    M.errorScale t ξ ^ a = T t ^ (-M.ν * a) * bracket ξ ^ a := by
  rw [errorScale,Real.mul_rpow (rpow_pos_of_pos (T_pos ht) _).le (bracket_pos ξ).le,
    ← Real.rpow_mul (T_pos ht).le]

theorem Model.hBound_of_symbol {M : Model d} {t : ℝ}
    (ht : 0 ≤ t) (hw : InH (b+a) r w) (hL : 0 ≤ L)
    (A : Space d → Mat₂) (hA : ∀ ξ, ‖A ξ‖ ≤ L * M.errorScale t ξ ^ a)
    (g : Space d → CPlane)
    (hg : ∀ᵐ ξ ∂volume, quad (g ξ) = quad (ampPair w ξ))
    (h : ∀ᵐ ξ ∂volume, quad (ampPair f ξ) ≤ quad (CPlane.lift (A ξ) (g ξ))) :
    HBound b r f (√2 * L * T t ^ (-M.ν * a) * hNorm (b+a) r w) := by
  have hT := T_pos ht
  apply hBound_of_quad hw (by positivity)
  filter_upwards [hg,h] with ξ hg' hξ
  refine (hξ.trans (quad_op (hA ξ) (g ξ))).trans_eq ?_
  simp only [hg',M.scale_pow ht ξ a,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end FLRW
