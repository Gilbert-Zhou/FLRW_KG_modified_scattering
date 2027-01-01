import FLRW.LongRange.Wronskian
import FLRW.LongRange.WeightedMean

/-! The two residual linear terms are o(T^(-β)). -/
noncomputable section
open Real Filter Topology Set
namespace FLRW
variable {d : ℕ} {M : Model d} {u w : Path d} {a : ℝ → ℝ} {B : CField d}

theorem Model.speed_residual (hp : M.p ≤ M.pc) :
    Tendsto (fun t => T t ^ M.β * M.speedSq t) atTop (𝓝 0) := by
  have h : 0 < 2*M.α - M.β := by linarith [M.expansion,M.β_le_one_iff.mpr hp]
  refine (timePower_decay h).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Model.speedSq,← rpow_add (T_pos ht)]
  congr 1
  ring

theorem Model.potential_residual (hp : M.p ≤ M.pc) :
    Tendsto (fun t => T t ^ M.β * (M.q/T t^2)) atTop (𝓝 0) := by
  have h : 0 < 2 - M.β := by linarith [M.β_le_one_iff.mpr hp]
  have h0 := (timePower_decay h).const_mul M.q
  rw [mul_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [show -(2-M.β) = M.β + -2 by ring, rpow_add (T_pos ht),rpow_neg (T_pos ht).le,
    rpow_two,div_eq_mul_inv,mul_left_comm]

theorem Probe.pairingLimit (ψ : Probe d) (hp : M.p ≤ M.pc)
    (hu : M.EnergySolution u) (hw : M.Linear (1/2) w) (hc : M.LongComparison u w)
    (hB : InH (1/2) 0 B) (hs : ∀ t ≥ (0:ℝ), M.Spectral t B (w t)) (ha : LateBound a) :
    Tendsto (fun t => T t ^ M.β * ψ.pairedRate M u a t -
      a t * (M.lam * ψ.nonlinear M (M.C₀ t B))) atTop (𝓝 0) := by
  have hb := (hc.late_bounds hu hw).1
  have h₁ := (hb.observe ψ.lap).zero_mul (Model.speed_residual hp)
  have h₂ := (hb.observe ψ.vec).zero_mul (Model.potential_residual hp)
  have h₃ := (hc.nonlinear hp hu hw hB hs ψ).const_mul M.lam
  have h := (h₁.sub h₂).add h₃
  rw [sub_zero,mul_zero,add_zero] at h
  refine (ha.mul_zero h).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have hT : T t ^ M.β * T t ^ (-M.β) = 1 := by
    rw [← rpow_add (T_pos ht),add_neg_cancel,rpow_zero]
  unfold pairedRate curvature position Model.physicalRate
  linear_combination -(a t * M.lam * ψ.nonlinear M (u t).1) * hT

end FLRW
