import FLRW.Analysis.Representation
import FLRW.Linear.Free
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Spatial Hölder regularity from a fractional angular-frequency moment. -/
noncomputable section
open MeasureTheory Real PDE.Analysis.Fourier
namespace FLRW
variable {d : ℕ} {s τ : ℝ} {f : CField d}

@[simp] theorem norm_phasor (a : ℝ) : ‖phasor a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem phasor_sub (a b : ℝ) : phasor (a-b) = phasor a / phasor b := by
  rw [phasor,phasor,phasor,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

theorem phasor_lipschitz (a b : ℝ) : ‖phasor a - phasor b‖ ≤ |a-b| := by
  have h : ‖phasor (a-b) - 1‖ ≤ |a-b| := by
    rw [phasor,mul_comm,← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hb : phasor b ≠ 0 := Complex.exp_ne_zero _
  rw [phasor_sub,div_sub_one hb,norm_div,norm_phasor,div_one] at h
  exact h

theorem phasor_holder (ht : 0 < τ) (ht' : τ ≤ 1) (a b : ℝ) :
    ‖phasor a - phasor b‖ ≤ 2 * |a-b| ^ τ := by
  rcases le_total |a-b| 1 with h | h
  · have hh := self_le_rpow_of_le_one (abs_nonneg _) h ht'
    exact (phasor_lipschitz _ _).trans (hh.trans (le_mul_of_one_le_left
      (rpow_nonneg (abs_nonneg _) _) (by norm_num)))
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_phasor,norm_phasor]
    linarith [one_le_rpow h ht.le]

theorem phase_difference (ht : 0 < τ) (ht' : τ ≤ 1) (x y ξ : Space d) :
    ‖phasor (inner ℝ ξ x) - phasor (inner ℝ ξ y)‖ ≤ 2 * ‖x-y‖ ^ τ * weight τ 0 ξ := by
  refine (phasor_holder ht ht' _ _).trans ?_
  rw [← inner_sub_right,weight_noLog,mul_assoc,mul_comm (‖x-y‖ ^ τ),
    ← mul_rpow (bracket_pos _).le (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) ?_ ht.le) (by norm_num)
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _))

theorem inverse_integrable (hi : Integrable ((FT f) : Space d → ℂ)) (x : Space d) :
    Integrable (fun ξ => phasor (inner ℝ ξ x) • FT f ξ) := by
  have hc : Continuous (fun ξ => phasor (inner ℝ ξ x)) := by unfold phasor; fun_prop
  refine hi.norm.mono' (hc.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [norm_smul,norm_phasor,one_mul]

theorem InH.holder (hf : InH s 0 f) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hs : (d:ℝ)/2 < s-τ) (x y : Space d) :
    ‖representative f x - representative f y‖ ≤
      2 * embeddingConst d (s-τ) * hNorm s 0 f * ‖x-y‖ ^ τ := by
  have hi := (hf.fourier_L1 (by linarith)).1
  have hm := hf.moment (by linarith : (d:ℝ) < 2*(s-τ))
  let c := 2 * ‖x-y‖ ^ τ
  have hc : 0 ≤ c := by unfold c; positivity
  have hdiff : ‖(∫ ξ, phasor (inner ℝ ξ x) • FT f ξ) -
      (∫ ξ, phasor (inner ℝ ξ y) • FT f ξ)‖ ≤ c * (momentConst d (s-τ) * hNorm s 0 f) := by
    rw [← integral_sub (inverse_integrable hi x) (inverse_integrable hi y)]
    refine (norm_integral_le_of_norm_le (hm.1.const_mul c) ?_).trans ?_
    · filter_upwards with ξ
      rw [← sub_smul,norm_smul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (phase_difference ht ht' _ _ _) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hm.2 hc
  unfold representative unitaryFourierInvIntegral
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos unitaryFourierFactor_pos]
  refine (mul_le_mul_of_nonneg_left hdiff unitaryFourierFactor_pos.le).trans_eq ?_
  unfold c embeddingConst
  ring

end FLRW
