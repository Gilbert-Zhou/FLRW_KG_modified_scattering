import FLRW.LongRange.Vanishing

/-! Integrating (4.2) from infinity using the unscaled H¹ bound. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {u : Path d} {G : ℝ → Fin d → CField d}
  {t : ℝ} {D : Data d}

def unscaledFactor (M : Model d) :=
  |M.lam| / (M.p+1) * sobolevFactor d 1 (M.p+1) ^ (M.p+1)
def upperFactor (M : Model d) := M.α + 2 * |M.q| + M.β * M.unscaledFactor

theorem upperFactor_pos (hp : M.p ≤ M.pc) : 0 < M.upperFactor := by
  have h := sobolevFactor_nonneg (long_sobolev hp)
  have ha := M.α_pos
  have hb := M.β_pos
  have hp' := M.p_pos
  unfold upperFactor unscaledFactor
  positivity

theorem potential_uniform (hp : M.p ≤ M.pc) (ht : 0 ≤ t) (h : InH 1 0 (complexify D.1))
    (h₁ : hNorm 1 0 (complexify D.1) ≤ 1) :
    |M.energyPotential t D| ≤ M.unscaledFactor * T t ^ (-M.β) := by
  have hs := sobolevFactor_nonneg (long_sobolev hp)
  have hn : 0 ≤ M.potentialIntegral D.1 := integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _
  have hT := T_pos ht
  have hq : 0 < M.p+1 := by linarith [M.power]
  have hm := (long_power_integrable hp h).2.trans (rpow_le_rpow
    (mul_nonneg hs (hNorm_nonneg _ _ _)) (mul_le_of_le_one_right hs h₁) hq.le)
  rw [energyPotential,abs_mul,abs_div,abs_of_nonneg hn,
    abs_of_pos (mul_pos hq (rpow_pos_of_pos hT _)),Real.rpow_neg hT.le,unscaledFactor]
  refine (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ |M.lam| / ((M.p+1)*T t^M.β))).trans_eq ?_
  rw [← div_div,div_eq_mul_inv (|M.lam| / _),mul_right_comm]

theorem correction_uniform (hp : M.p ≤ M.pc) (ht : 0 ≤ t) (h₁ : ‖D.1‖ ≤ 1) :
    |M.energyCorrection t D| ≤ |M.q| * T t ^ (-M.β) := by
  have hT := T_pos ht
  rw [energyCorrection,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*T t^2),
    abs_of_nonneg (sq_nonneg ‖D.1‖)]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h₁)).trans ?_
  have h : T t ^ (-(2:ℝ)) ≤ T t ^ (-M.β) := rpow_le_rpow_of_exponent_le (one_le_T ht)
    (by linarith [M.β_le_one_iff.mpr hp])
  rw [rpow_neg hT.le,rpow_two] at h
  rw [← div_div,div_eq_mul_inv (|M.q| / _)]
  exact mul_le_mul (div_le_self (abs_nonneg _) (by norm_num)) h (by positivity) (abs_nonneg _)

theorem EnergyTrace.rate_uniform (h : M.EnergyTrace u G) (hp : M.p ≤ M.pc) (ht : 0 ≤ t)
    (hn : dataNorm (1/2) (u t) ≤ 1) :
    -(M.upperFactor * T t ^ (-M.β)) ≤ T t * M.rateAlong u G t := by
  obtain ⟨h₁,hg,_⟩ := h.grad_control ht
  have hG := pow_le_one₀ (show 0 ≤ gradNorm (G t) from sqrt_nonneg _) (hg.trans hn) (n := 2)
  have hS : M.speedSq t * gradNorm (G t)^2 ≤ T t ^ (-M.β) :=
    (mul_le_of_le_one_right (M.speedSq_pos ht).le hG).trans
      (rpow_le_rpow_of_exponent_le (one_le_T ht) (by linarith [M.expansion,M.β_le_one_iff.mpr hp]))
  have hc := (le_abs_self _).trans (correction_uniform hp ht (h₁.trans hn))
  rw [dataNorm_energy] at hn
  have hf : hNorm 1 0 (complexify (u t).1) ≤ 1 := by linarith [norm_nonneg (u t).2]
  have hv := (abs_le.mp (potential_uniform hp ht (D := u t) (h.grad t ht).inH hf)).1
  rw [rateAlong,M.energyRate_scaled ht,upperFactor]
  linarith only [hc,mul_le_mul_of_nonneg_left hv M.β_pos.le,
    mul_le_mul_of_nonneg_left hS M.α_pos.le]

theorem EnergyTrace.upper (h : M.EnergyTrace u G) (hp : M.p ≤ M.pc)
    (hz : Tendsto (fun t => dataNorm (1/2) (u t)) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, M.energyAlong u G t ≤ C * T t ^ (-M.β) := by
  refine ⟨M.upperFactor/M.β,div_pos (upperFactor_pos hp) M.β_pos,
    upper_from_infinity M.β_pos h.ac h.deriv (h.energy_zero hp hz) ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),hz.eventually (gt_mem_nhds zero_lt_one)] with t ht hn
  exact h.rate_uniform hp ht (le_of_lt hn)

end FLRW.Model
