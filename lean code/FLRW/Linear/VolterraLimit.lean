import FLRW.Linear.Volterra

/-! The limit, derivative and parameter symmetry of the Volterra solution. -/
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace FLRW.Volterra

variable {X E : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : ℝ × X → E →L[ℝ] E} {C : ℝ} {t : ℝ}

lemma solution_eq_of_eq (b : E) {x y : X} (h : ∀ t ≥ (0:ℝ), A (t,x) = A (t,y))
    (ht : 0 ≤ t) : solution A b (t,x) = solution A b (t,y) := by
  apply tsum_congr
  intro n
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [term]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs' := ht.trans (le_of_lt (show t < s from hs))
    dsimp only
    rw [h _ hs',ih hs']

namespace Controlled

variable (h : Controlled A C) (b : E)
include h

theorem apply_solution_bound (ht : 0 ≤ t) (x : X) :
    ‖A (t,x) (solution A b (t,x))‖ ≤ C * (exp C * ‖b‖) * (T t)⁻¹ ^ 2 := by
  calc
    _ ≤ ‖A (t,x)‖ * ‖solution A b (t,x)‖ := (A (t,x)).le_opNorm _
    _ ≤ C * (T t)⁻¹ ^ 2 * (exp C * ‖b‖) := mul_le_mul (h.bound t ht x)
      (h.solution_bound b ht x) (norm_nonneg _) (mul_nonneg h.nonneg (sq_nonneg _))
    _ = _ := by ring

theorem apply_solution_integrable (ht : 0 ≤ t) (x : X) :
    IntegrableOn (fun y => A (y,x) (solution A b (y,x))) (Ioi t) volume := by
  have hc := time_slice (h.continuous.clm_apply (h.solution_continuous b)) x
  have hs : Ioi t ⊆ Ici (0:ℝ) := (Ioi_subset_Ioi ht).trans Ioi_subset_Ici_self
  apply ((integrable_invT_sq ht).const_mul (C * (exp C * ‖b‖))).mono'
    ((hc.mono hs).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with y hy
  exact h.apply_solution_bound b (hs hy) x

theorem solution_error (ht : 0 ≤ t) (x : X) :
    ‖solution A b (t,x) - b‖ ≤ C * (exp C * ‖b‖) * (T t)⁻¹ := by
  rw [h.integral_eq b ht x, sub_right_comm, sub_self, zero_sub, norm_neg]
  have hi := (integrable_invT_sq ht).const_mul (C * (exp C * ‖b‖))
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with y hy
    exact h.apply_solution_bound b (ht.trans (le_of_lt (show t < y from hy))) x
  rw [integral_const_mul,integral_invT_sq ht]

theorem solution_limit (x : X) :
    Tendsto (fun t => solution A b (t,x)) atTop (𝓝 b) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu : Tendsto (fun t => C * (exp C * ‖b‖) * (T t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_T).const_mul (C * (exp C * ‖b‖))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact h.solution_error b ht x

theorem solution_deriv (ht : 0 ≤ t) (x : X) :
    HasDerivWithinAt (fun y => solution A b (y,x)) (A (t,x) (solution A b (t,x))) (Ici 0) t := by
  have hd := (hasDerivWithinAt_tail
    (time_slice (h.continuous.clm_apply (h.solution_continuous b)) x)
    (h.apply_solution_integrable b le_rfl x) ht).const_sub b
  rw [neg_neg] at hd
  exact hd.congr (fun _ hy => h.integral_eq b hy x) (h.integral_eq b ht x)

end Controlled
end FLRW.Volterra
