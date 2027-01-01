import FLRW.Analysis.FiniteLp
import FLRW.Analysis.FrequencyBall
import FLRW.GradientNorm

/-! Finite-exponent Bernstein and its sharp scaling. -/
noncomputable section
open Set Real MeasureTheory
namespace FLRW
variable {d : ℕ} {R A q : ℝ} {f : CField d}

def dimensionLoss (d : ℕ) (q : ℝ) := (d:ℝ) * (1/2 - 1/q)
def bernsteinFactor (d : ℕ) (q : ℝ) := bernsteinConst d ^ ((q-2)/q)

theorem dimensionLoss_nonneg (d : ℕ) (hq : 2 ≤ q) : 0 ≤ dimensionLoss d q :=
  mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq))

theorem bernsteinFactor_nonneg (d : ℕ) (q : ℝ) : 0 ≤ bernsteinFactor d q :=
  Real.rpow_nonneg (bernsteinConst_nonneg _) _

theorem qbound_of_ae (hq : 2 ≤ q) (hA : 0 ≤ A) (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ A * ‖f‖) :
    QBound q f (A ^ ((q-2)/q) * ‖f‖) := by
  have hp : 0 < q := by linarith
  have hq2 := sub_nonneg.mpr hq
  have hi := (lp_sq_integrable f).const_mul ((A * ‖f‖) ^ (q-2))
  have he : ∀ᵐ x ∂volume, ‖f x‖ ^ q ≤ (A * ‖f‖) ^ (q-2) * ‖f x‖ ^ 2 := by
    filter_upwards [hb] with x hx
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (rpow_le_rpow (norm_nonneg _) hx hq2) (sq_nonneg _))
    rw [← Real.rpow_two,← Real.rpow_add_of_nonneg (norm_nonneg _) hq2 (by norm_num),
      sub_add_cancel]
  have hm : Integrable (fun x => ‖f x‖ ^ q) := by
    refine hi.mono' ((continuous_norm.rpow_const (fun _ => Or.inr hp.le)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)) ?_
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hx
  refine QBound.of_integral hp (by positivity) hm ((integral_mono_ae hm hi he).trans_eq ?_)
  rw [integral_const_mul,← lp_two_sq,Real.mul_rpow hA (norm_nonneg _),
    Real.mul_rpow (Real.rpow_nonneg hA _) (norm_nonneg _),← Real.rpow_mul hA,
    div_mul_cancel₀ _ hp.ne',mul_assoc,← Real.rpow_two,
    ← Real.rpow_add_of_nonneg (norm_nonneg _) hq2 (by norm_num),sub_add_cancel]

theorem InBall.bernstein (h : InBall R f) (hR : 0 ≤ R) (hq : 2 ≤ q) :
    QBound q f (bernsteinFactor d q * R ^ dimensionLoss d q * ‖f‖) := by
  have hb := h.bernstein_top hR
  have hc := bernsteinConst_nonneg d
  have he := qbound_of_ae (f := f) hq
    (mul_nonneg hc (rpow_nonneg hR ((d:ℝ)/2))) (hb.1.ae_le.mono fun _ hx => hx.trans hb.2)
  rw [Real.mul_rpow hc (rpow_nonneg hR _),← Real.rpow_mul hR] at he
  have e : (d:ℝ)/2 * ((q-2)/q) = dimensionLoss d q := by
    have hq' : 0 < q := by linarith
    unfold dimensionLoss
    field_simp
  rw [e] at he
  exact he

end FLRW
