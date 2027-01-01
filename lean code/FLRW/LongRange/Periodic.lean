import FLRW.ParameterFacts
import Mathlib.Algebra.Field.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The bounded primitive of a zero-mean periodic function, also used for
the vector-valued normal form. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P : ℝ → E} {L : ℝ}

def periodMean (L : ℝ) (P : ℝ → E) := L⁻¹ • ∫ x in (0:ℝ)..L, P x
def oscillatoryPrimitive (L : ℝ) (P : ℝ → E) (t : ℝ) :=
  ∫ x in (0:ℝ)..t, P x - periodMean L P

theorem centered_integral (hL : 0 < L) (hP : Continuous P) :
    (∫ x in (0:ℝ)..L, P x - periodMean L P) = 0 := by
  rw [intervalIntegral.integral_sub (hP.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero,periodMean,smul_inv_smul₀ hL.ne',sub_self]

theorem primitive_derivative (hP : Continuous P) (L t : ℝ) :
    HasDerivAt (oscillatoryPrimitive L P) (P t - periodMean L P) t := by
  have h : Continuous (fun x => P x - periodMean L P) := hP.sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem primitive_periodic (hL : 0 < L) (hP : Continuous P) (hper : Function.Periodic P L) :
    Function.Periodic (oscillatoryPrimitive L P) L := by
  have hp : Function.Periodic (fun x => P x - periodMean L P) L := fun x => by simp only [hper x]
  intro t
  unfold oscillatoryPrimitive
  rw [hp.intervalIntegral_add_eq_add 0 t
    (fun a b => (hP.sub continuous_const).intervalIntegrable a b),zero_add,
    centered_integral hL hP,add_zero]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem periodic_bound (hL : 0 < L) (hP : Continuous P) (hper : Function.Periodic P L) :
    ∃ C : ℝ, ∀ t, ‖P t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn hP.continuousOn
  refine ⟨C,fun t => ?_⟩
  obtain ⟨x,hx,he⟩ := hper.exists_mem_Ico₀ hL t
  rw [he]
  exact hC _ (Ico_subset_Icc_self hx)

theorem primitive_bound (hL : 0 < L) (hP : Continuous P) (hper : Function.Periodic P L) :
    ∃ C : ℝ, ∀ t, ‖oscillatoryPrimitive L P t‖ ≤ C :=
  periodic_bound hL (continuous_iff_continuousAt.mpr fun t =>
    (primitive_derivative hP L t).continuousAt) (primitive_periodic hL hP hper)

end FLRW
