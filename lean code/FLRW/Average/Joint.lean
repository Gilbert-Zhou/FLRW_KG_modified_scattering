import FLRW.Flow.CenteredSize
import Mathlib.Analysis.Calculus.FDeriv.Partial

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d)

lemma K_joint_deriv (z : ℂ) (t : ℝ) :
    HasFDerivAt (Function.uncurry M.K)
      ((M.KD z t).coprod (ContinuousLinearMap.toSpanSingleton ℝ (M.oscillatory z t))) (z,t) := by
  have he : Continuous (fun q : ℂ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ
      (M.oscillatory q.1 q.2)) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous.comp M.oscillatory_cont
  exact (hasStrictFDerivAt_uncurry_coprod (u := (z,t)) (f := M.K) (f₁ := M.KD)
    (f₂ := fun w s => ContinuousLinearMap.toSpanSingleton ℝ (M.oscillatory w s))
    (.of_forall fun p => M.K_space p.1 p.2)
    (.of_forall fun p => (M.K_time p.1 p.2).hasFDerivAt)
    M.KD_cont.continuousAt he.continuousAt).hasFDerivAt

lemma K_chain {z : ℝ → ℂ} {p : ℝ → ℝ} {t q : ℝ} {w : ℂ}
    (hz : HasDerivAt z w t) (hp : HasDerivAt p q t) :
    HasDerivAt (fun y => M.K (z y) (p y))
      (M.KD (z t) (p t) w + q • M.oscillatory (z t) (p t)) t := by
  have h := (M.K_joint_deriv (z t) (p t)).comp_hasDerivAt t (hz.prodMk hp)
  exact h

lemma K_time_bound (z : ℂ) (s t : ℝ) :
    ‖M.K z t-M.K z s‖ ≤ M.oscillatoryConst * ‖z‖ ^ M.p * |t-s| := by
  have h := M.oscillatory_time_cont z
  rw [K,K,← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 s) (h.intervalIntegrable s t),add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => M.oscillatory_norm z y)

end FLRW.Model
