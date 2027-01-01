import FLRW.Slope.Nodal

/-! Real component restrictions and the complex line estimate. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
open Hardy
variable {f g : ℝ → ℂ} {q β : ℝ}

def jumpℂ (g : ℝ → ℂ) (q β x y : ℝ) := ‖g x-g y‖^q / |x-y|^(1+β)

def energyℂ (g : ℝ → ℂ) (q β : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (jumpℂ g q β x y)

lemma projection (P : ℂ →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖)
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hi : Integrable (fun x => ‖f x‖^2)) (hq : 1 ≤ q) (hβ : 0 < β) (hb : β < 1) :
    (∀ᵐ t ∂volume, P (f t) = 0 → P (g t) = 0) ∧
    (∫⁻ x, ENNReal.ofReal (density q β |P (f x)| |P (g x)|)) ≤
      ENNReal.ofReal (2 * lineCost q β) * energyℂ g q β := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hd' : ∀ x, HasDerivAt (fun t => P (f t)) (P (g x)) x :=
    fun x => P.hasFDerivAt.comp_hasDerivAt x (hd x)
  have hi' : Integrable (fun x => P (f x) ^ 2) := by
    refine hi.mono' ((P.continuous.comp hf).pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hP _) _
  refine ⟨derivative_on_zeros hd', (real_line hd' (P.continuous.comp hg) hi' hq hβ hb).trans
    (mul_le_mul_right ?_ _)⟩
  refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  unfold jump jumpℂ
  rw [← map_sub]
  exact div_le_div_of_nonneg_right (rpow_le_rpow (abs_nonneg _) (hP _) (zero_le_one.trans hq))
    (by positivity)

def baseCost (q β : ℝ) := 2^(q+β) * (2*lineCost q β + 2*lineCost q β)

lemma baseCost_pos (q β : ℝ) : 0 < baseCost q β := by
  have := lineCost_pos q β
  unfold baseCost
  positivity

theorem complex_line (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hi : Integrable (fun x => ‖f x‖^2)) (hq : 1 ≤ q) (hβ : 0 < β) (hb : β < 1) :
    (∫⁻ x, ENNReal.ofReal (density q β ‖f x‖ ‖g x‖)) ≤
      ENNReal.ofReal (baseCost q β) * energyℂ g q β := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨hr,h1⟩ := projection Complex.reCLM Complex.abs_re_le_norm hd hg hi hq hβ hb
  obtain ⟨him,h2⟩ := projection Complex.imCLM Complex.abs_im_le_norm hd hg hi hq hβ hb
  have h := add_le_add h1 h2
  have hm : Measurable (fun x => ENNReal.ofReal (density q β |(f x).re| |(g x).re|)) := by
    unfold density
    fun_prop
  have hl := lineCost_pos q β
  simp only [Complex.reCLM_apply,Complex.imCLM_apply] at h
  rw [← lintegral_add_left hm,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  rw [baseCost,ENNReal.ofReal_mul (by positivity),mul_assoc]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hr,him] with x hx hy
  rw [← ENNReal.ofReal_add (density_nn _ _ (abs_nonneg _) (abs_nonneg _))
    (density_nn _ _ (abs_nonneg _) (abs_nonneg _)),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (component_bound hx hy hq hβ.le)

end FLRW.Slope
