import FLRW.Linear.VolterraBounds
import FLRW.Linear.Phase

/-!
Linear Volterra iteration with terminal data on the entire half-line.
The bound on A is in operator norm. The frequency parameter need not range
over a compact set. Integrability and summability are proved before taking
the integral of the series.
-/
noncomputable section
open Filter Topology Set MeasureTheory Real
namespace FLRW.Volterra

variable {X E : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : ℝ × X → E →L[ℝ] E} {C : ℝ} {t : ℝ}

structure Controlled (A : ℝ × X → E →L[ℝ] E) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  continuous : ContinuousOn A (halfStrip X)
  bound : ∀ t ≥ (0 : ℝ), ∀ x : X, ‖A (t,x)‖ ≤ C * (T t)⁻¹ ^ 2

def term (A : ℝ × X → E →L[ℝ] E) (b : E) : ℕ → ℝ × X → E
  | 0 => fun _ => b
  | n+1 => fun z => -(∫ y in Ioi z.1, A (y,z.2) (term A b n (y,z.2)))

def solution (A : ℝ × X → E →L[ℝ] E) (b : E) (z : ℝ × X) : E :=
  ∑' n, term A b n z

theorem time_slice {f : ℝ × X → E} (h : ContinuousOn f (halfStrip X)) (x : X) :
    ContinuousOn (fun t => f (t,x)) (Ici 0) :=
  h.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ht)

theorem bound_apply (h : Controlled A C) {b : E} {n : ℕ} {f : ℝ × X → E}
    (hf : ∀ y ≥ (0:ℝ), ∀ x, ‖f (y,x)‖ ≤ major C n y * ‖b‖)
    (ht : 0 ≤ t) (x : X) :
    ‖A (t,x) (f (t,x))‖ ≤ integrand C n t * ‖b‖ := by
  rw [integrand, mul_assoc]
  exact ((A (t,x)).le_opNorm _).trans (mul_le_mul (h.bound t ht x)
    (hf t ht x) (norm_nonneg _) (mul_nonneg h.nonneg (sq_nonneg _)))

namespace Controlled

variable (h : Controlled A C) (b : E)
include h

theorem term_bound (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : X) :
    ‖term A b n (t,x)‖ ≤ major C n t * ‖b‖ := by
  induction n generalizing t x with
  | zero => simp [term]
  | succ n ih =>
    rw [term,norm_neg]
    have hi := (integrand_integrable C n ht).mul_const ‖b‖
    refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with y hy
      exact bound_apply h ih (ht.trans (le_of_lt (show t < y from hy))) x
    · rw [integral_mul_const,integral_integrand C n ht]

theorem term_continuous (n : ℕ) : ContinuousOn (term A b n) (halfStrip X) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    rw [term]
    have hF := h.continuous.clm_apply ih
    refine ContinuousOn.neg (tail_continuousOn (l := Prod.fst) (A := halfStrip X)
      (f := fun (z : ℝ × X) y => A (y,z.2) (term A b n (y,z.2)))
      continuousOn_fst (fun _ hz => hz) ?_ ?_ ?_)
    · intro z _
      exact ((time_slice hF z.2).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · intro y hy
      exact hF.comp (continuousOn_const.prodMk continuousOn_snd) (fun _ _ => hy.le)
    · intro z _
      refine ⟨fun y => integrand C n y * ‖b‖, (integrand_integrable C n le_rfl).mul_const _,
        Eventually.of_forall fun w y hy => ?_⟩
      exact bound_apply h (h.term_bound b n) hy.le w.2

theorem term_summable (ht : 0 ≤ t) (x : X) : Summable (fun n => term A b n (t,x)) :=
  Summable.of_norm_bounded (summable_major C t ‖b‖) (fun n => h.term_bound b n t ht x)

theorem solution_continuous : ContinuousOn (solution A b) (halfStrip X) := by
  apply continuousOn_tsum (h.term_continuous b) ((Real.summable_pow_div_factorial C).mul_right ‖b‖)
  intro n z hz
  exact (h.term_bound b n _ hz z.2).trans
    (mul_le_mul_of_nonneg_right (major_le h.nonneg hz n) (norm_nonneg _))

theorem solution_bound (ht : 0 ≤ t) (x : X) :
    ‖solution A b (t,x)‖ ≤ exp C * ‖b‖ := by
  exact (tsum_of_norm_bounded ((major_sum C t).mul_right ‖b‖)
    (fun n => h.term_bound b n t ht x)).trans
    (mul_le_mul_of_nonneg_right (exp_bound h.nonneg ht) (norm_nonneg _))

theorem integrable_term (n : ℕ) (ht : 0 ≤ t) (x : X) :
    IntegrableOn (fun y => A (y,x) (term A b n (y,x))) (Ioi t) volume := by
  have hc := time_slice (h.continuous.clm_apply (h.term_continuous b n)) x
  have hs : Ioi t ⊆ Ici (0:ℝ) := (Ioi_subset_Ioi ht).trans Ioi_subset_Ici_self
  apply ((integrand_integrable C n ht).mul_const ‖b‖).mono'
    ((hc.mono hs).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with y hy
  exact bound_apply h (h.term_bound b n) (hs hy) x

theorem summable_integrals (ht : 0 ≤ t) (x : X) :
    Summable (fun n => ∫ y in Ioi t, ‖A (y,x) (term A b n (y,x))‖) := by
  have hs : Summable (fun n => major C (n+1) t * ‖b‖) :=
    (summable_nat_add_iff 1).mpr (summable_major C t ‖b‖)
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hs
  intro n
  have hi := (integrand_integrable C n ht).mul_const ‖b‖
  have hh := setIntegral_mono_on (h.integrable_term b n ht x).norm hi measurableSet_Ioi
    (fun y hy => bound_apply h (h.term_bound b n) (ht.trans (le_of_lt (show t < y from hy))) x)
  rwa [integral_mul_const,integral_integrand C n ht] at hh

theorem integral_eq (ht : 0 ≤ t) (x : X) :
    solution A b (t,x) = b - ∫ y in Ioi t, A (y,x) (solution A b (y,x)) := by
  unfold solution
  rw [(h.term_summable b ht x).tsum_eq_zero_add]
  simp only [term,tsum_neg,sub_eq_add_neg]
  congr 2
  rw [integral_tsum_of_summable_integral_norm (fun n => h.integrable_term b n ht x)
    (h.summable_integrals b ht x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact ((A (y,x)).map_tsum (h.term_summable b (ht.trans (le_of_lt (show t < y from hy))) x)).symm

end Controlled
end FLRW.Volterra
