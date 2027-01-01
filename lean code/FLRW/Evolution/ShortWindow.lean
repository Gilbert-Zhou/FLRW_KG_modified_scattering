import FLRW.Evolution.Trajectory
import FLRW.Flow.Exclusion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r R C : ℝ}

lemma fade_integrable (hb : 1 < M.β) (y : ℝ) : IntegrableOn M.fade (Ici y) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (sub_neg.mpr hb) y)

lemma fade_tail (hb : 1 < M.β) (y : ℝ) :
    (∫ t in Ioi y, M.fade t) = M.fade y / (M.β-1) := by
  unfold fade
  rw [integral_exp_mul_Ioi (sub_neg.mpr hb),← neg_sub M.β 1,neg_div_neg_eq,neg_sub]

lemma fade_total (hb : 1 < M.β) :
    (∫ t in forwardTime, M.fade t) = 1 / (M.β-1) := by
  rw [integral_Ici_eq_integral_Ioi,fade_tail hb,fade,mul_zero,exp_zero]

lemma fade_tends (hb : 1 < M.β) : Tendsto M.fade atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr hb)).mpr tendsto_id)

theorem RhsControl.short_window (hc : M.RhsControl s r C) (hb : 1 < M.β) :
    ∃ R : ℝ, 0 < R ∧ M.Window s r C R forwardTime := by
  have h : Continuous (fun x : ℝ => (1/(M.β-1))*(C*x^M.k)) :=
    continuous_const.mul (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr M.k_pos.le)))
  obtain ⟨R,hR,hsmall⟩ := exists_small_pos h.continuousAt
    (c := 1/4) (by rw [zero_rpow M.k_pos.ne',mul_zero,mul_zero]; norm_num)
  refine ⟨R,hR,hc,hR.le,Subset.rfl,measurableSet_Ici,fade_integrable hb 0,?_⟩
  rw [fade_total hb]
  exact hsmall.le

lemma Window.shrink {I : Set ℝ} (h : M.Window s r C R I) {D : ℝ} (hd : 0 ≤ D)
    (hd' : D ≤ R) : M.Window s r C D I := by
  refine ⟨h.ctl,hd,h.sub,h.meas,h.int,le_trans ?_ h.small⟩
  have hi : 0 ≤ ∫ t in I, M.fade t := integral_nonneg (fun t => (M.fade_pos t).le)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hd hd' M.k_pos.le) h.ctl.pos.le) hi

end FLRW.Model
