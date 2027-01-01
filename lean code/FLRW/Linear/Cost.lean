import FLRW.Linear.ActionMatrix
import FLRW.Linear.Reconstruct

/-! The Fourier-side action is the squared norm of the two scaled coordinates. -/
noncomputable section
open Real Set MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t : ℝ}

def cost (t : ℝ) (ξ : Space d) (z : CPlane) :=
  M.omega t ξ / M.m * ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 / (M.m * M.omega t ξ)

theorem cost_nonneg (t : ℝ) (ξ : Space d) (z : CPlane) : 0 ≤ M.cost t ξ z := by
  have h := M.omega_nonneg t ξ
  have hm := M.mass
  unfold cost
  positivity

theorem actionDensity_eq (s r t : ℝ) (u : Data d) (ξ : Space d) :
    M.actionDensity s r t u ξ = weight s r ξ ^ 2 * M.cost t ξ (freqPair u ξ) := rfl

theorem actionDensity_nonneg (s r t : ℝ) (u : Data d) (ξ : Space d) :
    0 ≤ M.actionDensity s r t u ξ := by
  rw [M.actionDensity_eq]
  exact mul_nonneg (sq_nonneg _) (M.cost_nonneg t ξ (freqPair u ξ))

theorem cost_eq (ht : 0 ≤ t) (ξ : Space d) (z : CPlane) :
    M.cost t ξ z = quad (CPlane.lift (M.actionMap t ξ) z) := by
  rw [quad_eq,CPlane.re_lift,CPlane.im_lift,M.actionMap_apply,M.actionMap_apply]
  simp only [quadR,CPlane.re_apply,CPlane.im_apply,mul_pow,div_pow,
    M.rootRatio_sq ht,M.rootProduct_sq ht,cost,Complex.sq_norm,Complex.normSq_apply]
  ring

def energyBound : ℝ := 2 * M.actionBound ^ 2

theorem energyBound_pos : 0 < M.energyBound := mul_pos (by norm_num) (pow_pos M.actionBound_pos _)

theorem cost_evolve (ht : 0 ≤ t) (ξ : Space d) (b : CPlane) :
    M.cost t ξ (CPlane.lift (M.evolve t ξ) b) ≤ M.energyBound * quad b := by
  rw [M.cost_eq ht,← CPlane.lift_comp]
  exact quad_op (M.actionForward_bound ht ξ) b

theorem quad_identify (ht : 0 ≤ t) (ξ : Space d) (z : CPlane) :
    quad (CPlane.lift (M.identify t ξ) z) ≤ M.energyBound * M.cost t ξ z := by
  rw [M.cost_eq ht,← M.actionBackward_eq ht,CPlane.lift_comp]
  exact quad_op (M.actionBackward_bound ht ξ) _

theorem cost_fst (ht : 0 ≤ t) (ξ : Space d) (z : CPlane) : ‖z.1‖ ^ 2 ≤ M.cost t ξ z :=
  (le_mul_of_one_le_left (sq_nonneg _) ((one_le_div M.mass).mpr (M.mass_le_omega ht ξ))).trans
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_pos M.mass (M.omega_pos ht ξ)).le))

theorem cost_snd (ht : 0 ≤ t) (ξ : Space d) (z : CPlane) :
    ‖z.2‖ ^ 2 ≤ M.m * M.omega t ξ * M.cost t ξ z := by
  rw [← div_le_iff₀' (mul_pos M.mass (M.omega_pos ht ξ))]
  exact le_add_of_nonneg_left (mul_nonneg (div_nonneg (M.omega_nonneg _ _) M.mass.le)
    (sq_nonneg _))

def velocityBound := M.m * max M.m 1

theorem velocityBound_pos : 0 < M.velocityBound :=
  mul_pos M.mass (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

theorem quad_cost (ht : 0 ≤ t) (ξ : Space d) (z : CPlane) :
    quad z ≤ (1 + M.velocityBound) * (bracket ξ * M.cost t ξ z) := by
  rw [add_mul,one_mul,← mul_assoc M.velocityBound]
  refine add_le_add ((M.cost_fst ht ξ z).trans (le_mul_of_one_le_left
    (M.cost_nonneg _ _ _) (one_le_bracket ξ))) ((M.cost_snd ht ξ z).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (M.cost_nonneg _ _ _)
  rw [velocityBound,mul_assoc]
  exact mul_le_mul_of_nonneg_left (M.omega_le_bracket ht ξ) M.mass.le

theorem actionDensity_meas (s r t : ℝ) (u : Data d) :
    AEStronglyMeasurable (M.actionDensity s r t u) volume := by
  have ha := (M.omega_continuous t).aestronglyMeasurable (μ := volume)
  have hp := freqPair_meas u
  simp only [show M.actionDensity s r t u = _ from funext (M.actionDensity_eq s r t u),
    cost,div_eq_mul_inv]
  refine ((continuous_weight s r).aestronglyMeasurable.pow 2).mul ?_
  exact ((ha.mul aestronglyMeasurable_const).mul (hp.fst.norm.pow 2)).add
    ((hp.snd.norm.pow 2).mul
      ((measurable_const.mul (M.omega_continuous t).measurable).inv.aestronglyMeasurable))

end FLRW.Model
