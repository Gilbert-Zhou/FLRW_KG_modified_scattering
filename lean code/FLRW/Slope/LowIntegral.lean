import FLRW.Slope.LowPoint

noncomputable section
open Real MeasureTheory Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {i : Fin d} {g : Space d → ℂ} {q β S M : ℝ} {x : Space d}

lemma low_point (hm : 0 < M) (hq : 2 < q) (hb : 0 < β) (he : q+β = 2*S)
    (hi : Integrable (squareStep (S-1) i g x)) :
    (∫⁻ z, ENNReal.ofReal (chosen i g q β x z)) ≤ ENNReal.ofReal
      (1 * ((2*M)^(q-2) * squareTotal (S-1) i g x +
        (2^q * (2/β * M^(-β))) * ‖g x‖^(2*S))) := by
  have ht := outside_integral hm (norm_nonneg (g x)) hb (by linarith : 0 < q)
  have hn (z : ℝ) : 0 ≤ (2*M)^(q-2) * squareStep (S-1) i g x z :=
    mul_nonneg (by positivity) (squareStep_nonneg ..)
  have h0 (z : ℝ) : 0 ≤ 2^q * outside q β M ‖g x‖ |z| :=
    mul_nonneg (by positivity) (outside_nn _ _ _ (norm_nonneg _) (abs_nonneg _))
  have hh := hi.const_mul ((2*M)^(q-2))
  have hl (z : ℝ) := (ENNReal.ofReal_le_ofReal (chosen_low i g x z hm hq he)).trans_eq
    (ENNReal.ofReal_add (hn z) (h0 z))
  refine (lintegral_mono hl).trans ?_
  rw [lintegral_add_left' hh.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hh (.of_forall hn),integral_const_mul,
    one_mul, ENNReal.ofReal_add (mul_nonneg (by positivity) (squareTotal_nonneg _ _ _ _))
      (by positivity)]
  refine add_le_add le_rfl ?_
  simp only [ENNReal.ofReal_mul (show 0 ≤ (2:ℝ)^q by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc (2^q),
    ENNReal.ofReal_mul (show 0 ≤ (2:ℝ)^q by positivity),← he]
  exact mul_le_mul_right ht _

end FLRW.Slope
