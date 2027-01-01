import FLRW.Slope.HighPoint

/-! Integrate an endpoint estimate with two nonnegative inputs. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {i : Fin d} {g : Space d → ℂ} {F G : Space d → ℝ}
  {q β C A B X Y : ℝ}

lemma integrate_total (hg : Measurable g) (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) (hf : Integrable F) (hj : Integrable G)
    (hx : (∫ x, F x) ≤ X) (hy : (∫ x, G x) ≤ Y)
    (h : ∀ᵐ x ∂volume, (∫⁻ z, ENNReal.ofReal (chosen i g q β x z)) ≤
      ENNReal.ofReal (C * (A * F x + B * G x))) :
    totalVar i g q β ≤ ENNReal.ofReal (2 * C * (A * X + B * Y)) := by
  have hi : Integrable (fun x => C * (A * F x + B * G x)) :=
    ((hf.const_mul A).add (hj.const_mul B)).const_mul C
  have hn : ∀ x, 0 ≤ C * (A * F x + B * G x) :=
    fun x => mul_nonneg hc (add_nonneg (mul_nonneg ha (hF x)) (mul_nonneg hb (hG x)))
  refine (orient i hg q β).trans ((mul_le_mul_right (lintegral_mono_ae h) _).trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),integral_const_mul,
    integral_add (hf.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    mul_assoc (2:ℝ),ENNReal.ofReal_mul (show 0 ≤ (2:ℝ) by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)) hc)) _

end FLRW.Slope
