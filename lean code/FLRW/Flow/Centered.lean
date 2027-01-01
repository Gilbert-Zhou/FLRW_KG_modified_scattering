import FLRW.Flow.OscillatorySize
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Periodic primitive K and its real derivative with respect to z. -/
noncomputable section
open Real Set Filter MeasureTheory Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d)

def K (z : ℂ) (t : ℝ) := ∫ r in (0:ℝ)..t, M.oscillatory z r
def KD (z : ℂ) (t : ℝ) := ∫ r in (0:ℝ)..t, M.oscillatoryD z r

theorem K_cont : Continuous (Function.uncurry M.K) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous M.oscillatory_cont

theorem KD_cont : Continuous (Function.uncurry M.KD) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous M.oscillatoryD_cont

theorem K_eq (z : ℂ) :
    M.K z = oscillatoryPrimitive (2*π) (fun t => M.forcingPhase t z) := by
  funext t
  rw [oscillatoryPrimitive,M.resonantMean]
  rfl

theorem K_periodic (z : ℂ) : Function.Periodic (M.K z) (2*π) := by
  rw [M.K_eq]
  exact primitive_periodic (by positivity) (M.forcingPhase_cont z) (M.forcingPhase_periodic z)

theorem K_time (z : ℂ) (t : ℝ) : HasDerivAt (M.K z) (M.oscillatory z t) t := by
  rw [M.K_eq,oscillatory,← M.resonantMean]
  exact primitive_derivative (M.forcingPhase_cont z) _ t

theorem oscillatory_time_cont (z : ℂ) : Continuous (M.oscillatory z) :=
  (M.forcingPhase_cont z).sub continuous_const

theorem oscillatoryD_time_cont (z : ℂ) : Continuous (M.oscillatoryD z) := by
  have h := M.oscillatoryD_cont.comp
    ((continuous_const (y := z)).prodMk (continuous_id (X := ℝ)))
  simpa only [Function.comp_def,Function.uncurry,id_eq] using h

theorem K_space (z : ℂ) (t : ℝ) : HasFDerivAt (fun w => M.K w t) (M.KD z t) z := by
  let R := ‖z‖+1
  have hs : Metric.ball (0:ℂ) R ∈ 𝓝 z :=
    Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball,R])
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := M.oscillatory) (F' := M.oscillatoryD)
    (bound := fun _ => M.oscillatoryConst * (M.p * R ^ M.k)) hs
    (Eventually.of_forall fun x => (M.oscillatory_time_cont x).aestronglyMeasurable)
    ((M.oscillatory_time_cont z).intervalIntegrable 0 t)
    (M.oscillatoryD_time_cont z).aestronglyMeasurable ?_ intervalIntegrable_const
    (Eventually.of_forall fun r x _ => M.oscillatory_deriv x r)
  filter_upwards with r x hx
  have hh : ‖x‖ < R := by simpa [Metric.mem_ball] using hx
  exact (M.oscillatoryD_norm x r).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg x) hh.le M.k_pos.le)
      M.p_pos.le) M.oscillatoryConst_pos.le)

theorem KD_periodic (z : ℂ) : Function.Periodic (M.KD z) (2*π) := by
  intro t
  have he : (fun w => M.K w (t+2*π)) = (fun w => M.K w t) :=
    funext fun w => M.K_periodic w t
  have h := M.K_space z (t+2*π)
  rw [he] at h
  exact h.unique (M.K_space z t)

end FLRW.Model
