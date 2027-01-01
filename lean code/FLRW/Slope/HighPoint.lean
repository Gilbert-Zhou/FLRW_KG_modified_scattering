import FLRW.Slope.Orient
import FLRW.Slope.Separate

/-! For S ≥ 2 use the maximal average of the second derivative. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {i : Fin d} {g b : Space d → ℂ} {q β S M : ℝ} {x : Space d}

lemma increment_half (i : Fin d) (g : Space d → ℂ) (x : Space d) (z : ℝ)
    (h : ‖g (x+z • axis i)‖ ≤ ‖g x‖) : ‖g (x+z • axis i) - g x‖ ≤ 2 * ‖g x‖ :=
  (norm_sub_le _ _).trans (by linarith)

lemma chosen_cap (h : LineDeriv i g b) (hb : Continuous b)
    (hx : dirMax i (fun w => ENNReal.ofReal ‖b w‖) x < ⊤)
    (hq : 0 ≤ q) (β z : ℝ) :
    chosen i g q β x z ≤ 2^q * cap q β ‖g x‖ (maxAlong i b x) |z| := by
  have hv := maxAlong_nonneg i b x
  unfold chosen
  split
  · next hd =>
    have hh : ‖g (x+z • axis i)-g x‖ ≤ 2 * min ‖g x‖ (|z| * maxAlong i b x) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      exact le_min (increment_half _ _ _ _ hd) (by simpa only [mul_assoc] using h.increment hb hx z)
    have he := rpow_le_rpow (norm_nonneg _) hh hq
    rw [mul_rpow (by norm_num) (le_min (norm_nonneg _) (by positivity))] at he
    rw [variation,cap,← mul_div_assoc]
    exact div_le_div_of_nonneg_right he (by positivity)
  exact mul_nonneg (by positivity) (cap_nn _ _ (norm_nonneg _) hv (abs_nonneg _))

lemma high_point (h : LineDeriv i g b) (hbc : Continuous b)
    (hx : dirMax i (fun w => ENNReal.ofReal ‖b w‖) x < ⊤)
    (hM : 0 < M) (hb : 0 < β) (hs : β < S) (he : q+β = 2*S) :
    (∫⁻ z, ENNReal.ofReal (chosen i g q β x z)) ≤ ENNReal.ofReal
      (2^q * capCost q β * (M^(-β) * ‖g x‖^(2*S) + M^(S-β) * (maxAlong i b x)^S)) := by
  have hq : β < q := by linarith
  have hv := maxAlong_nonneg i b x
  have hc := capCost_pos hb hq
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
    (chosen_cap h hbc hx (hb.trans hq).le β z)).trans ?_
  simp only [ENNReal.ofReal_mul (show 0 ≤ (2:ℝ)^q by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc,
    ENNReal.ofReal_mul (show 0 ≤ (2:ℝ)^q by positivity)]
  exact mul_le_mul_right ((cap_integral (norm_nonneg _) hv hb hq).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (separate (norm_nonneg _) hv hM hb.le hs he) hc.le))) _

end FLRW.Slope
