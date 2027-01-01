import FLRW.Quadratic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Fourier L¹ moments of any real nonnegative order with a strict Sobolev margin. -/
noncomputable section
open Real Set MeasureTheory
namespace FLRW
variable {d : ℕ} {s τ : ℝ} {f : CField d}

theorem integral_mul_norm_le {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {a : X → ℝ} {b : X → E}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, a x * ‖b x‖ ∂μ) ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (ha.toLp _) (hb.norm.toLp _))
  rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm b hb.aestronglyMeasurable,L2.inner_def] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [ha.coeFn_toLp,hb.norm.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem weight_L2 (h : (d : ℝ) < 2*s) :
    MemLp (weight (-s) 0 : Space d → ℝ) 2 volume := by
  have hd : (Module.finrank ℝ (Space d) : ℝ) < 2*s := by simpa [Space] using h
  rw [memLp_two_iff_integrable_sq_norm (continuous_weight _ _).aestronglyMeasurable]
  apply (integrable_rpow_neg_one_add_norm_sq (μ := volume) hd).congr
  filter_upwards with ξ
  rw [Real.norm_eq_abs,sq_abs,weight_noLog,← Real.rpow_mul_natCast (bracket_pos ξ).le,
    show -(2*s)/2 = -s by ring,← bracket_sq ξ,← Real.rpow_natCast_mul (bracket_pos ξ).le]
  congr 1
  ring

def momentConst (d : ℕ) (s : ℝ) :=
  (eLpNorm (weight (-s) 0 : Space d → ℝ) 2 volume).toReal

theorem momentConst_nonneg (d : ℕ) (s : ℝ) : 0 ≤ momentConst d s := ENNReal.toReal_nonneg

theorem InH.moment (hf : InH s 0 f) (h : (d : ℝ) < 2*(s-τ)) :
    Integrable (fun ξ => weight τ 0 ξ * ‖FT f ξ‖) ∧
    (∫ ξ, weight τ 0 ξ * ‖FT f ξ‖) ≤ momentConst d (s-τ) * hNorm s 0 f := by
  have he : (fun ξ => weight τ 0 ξ * ‖FT f ξ‖) =
      (fun ξ => weight (-(s-τ)) 0 ξ * ‖weighted s 0 f ξ‖) := by
    funext ξ
    rw [weighted,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _),← mul_assoc,
      ← weight_add,add_zero,show -(s-τ)+s = τ by ring]
  rw [he]
  exact ⟨(weight_L2 h).integrable_mul (MemLp.norm hf),integral_mul_norm_le (weight_L2 h) hf⟩

theorem InH.fourier_L1 (hf : InH s 0 f) (h : (d : ℝ)/2 < s) :
    Integrable (↑(FT f) : Space d → ℂ) ∧
    (∫ ξ, ‖FT f ξ‖) ≤ momentConst d s * hNorm s 0 f := by
  have hm := hf.moment (by linarith : (d : ℝ) < 2*(s-0))
  simp only [weight_basic,one_mul,sub_zero] at hm
  exact ⟨(integrable_norm_iff (Lp.aestronglyMeasurable _)).mp hm.1,hm.2⟩

end FLRW
