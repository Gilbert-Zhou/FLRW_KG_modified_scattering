import FLRW.LongRange.Upper

/-! Two lower bounds: keep the sharp coefficient 2α, then use the unscaled
gradient tending to zero. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {u : Path d} {G : ℝ → Fin d → CField d}
  {t e B : ℝ}

theorem relative_decay (hp : M.p ≤ M.pc) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hB : 0 < B) (hu : e ≤ B * T t ^ (-M.β)) :
    M.relativeError t e ≤ (M.correctionFactor + M.potentialFactor * B^(M.k/2)) *
      T t ^ (-min 2 (M.β * (M.k/2))) := by
  have hT := T_pos ht
  rw [relativeError,potentialRatio,add_mul,mul_assoc M.potentialFactor]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ M.correctionFactor_nonneg
    rw [inv_pow,← Real.rpow_two,← Real.rpow_neg hT.le]
    exact rpow_le_rpow_of_exponent_le (one_le_T ht) (neg_le_neg (min_le_left _ _))
  · apply mul_le_mul_of_nonneg_left _ (potentialFactor_nonneg hp)
    refine (rpow_le_rpow he hu (half_pos M.k_pos).le).trans ?_
    rw [mul_rpow hB.le (rpow_nonneg hT.le _),← rpow_mul hT.le,neg_mul]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (one_le_T ht) (neg_le_neg (min_le_right _ _)))
      (rpow_nonneg hB.le _)

theorem EnergyTrace.late_positive (h : M.EnergyTrace u G) (hp : M.p ≤ M.pc)
    (hu : M.EnergySolution u) (hz : Tendsto (fun t => dataNorm (1/2) (u t)) atTop (𝓝 0))
    (hne : ¬EqOn u 0 forwardTime) : ∀ᶠ t in atTop, 0 < M.energyAlong u G t := by
  filter_upwards [h.late_comparison hp hz,eventually_ge_atTop (0:ℝ)] with t hc ht
  have he : 0 < M.quadraticAlong u G t := lt_of_le_of_ne (M.E₀_nonneg ht _ _)
    (fun h0 => hne (h.zero_at hp hu ht h0.symm))
  linarith

theorem EnergyTrace.first_lower (h : M.EnergyTrace u G) (hp : M.p ≤ M.pc)
    (hz : Tendsto (fun t => dataNorm (1/2) (u t)) atTop (𝓝 0))
    (hpos : ∀ᶠ t in atTop, 0 < M.energyAlong u G t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, C * T t ^ (-(2*M.α)) ≤ M.energyAlong u G t := by
  obtain ⟨B,hB,hu⟩ := h.upper hp hz
  let b := min 2 (M.β * (M.k/2))
  have hb : 0 < b := lt_min (by norm_num) (mul_pos M.β_pos (half_pos M.k_pos))
  let A := M.correctionFactor + M.potentialFactor * (2*B)^(M.k/2)
  let D := 2+M.β+2*M.α
  have hA : 0 ≤ A := add_nonneg M.correctionFactor_nonneg
    (mul_nonneg (potentialFactor_nonneg hp) (rpow_nonneg (by positivity) _))
  have hD : 0 ≤ D := by unfold D; linarith [M.β_pos,M.α_pos]
  refine lower_from_rate hb (by positivity : 0 ≤ D * A * 2) h.ac h.deriv hpos ?_
  filter_upwards [h.late_comparison hp hz,hu,eventually_ge_atTop (0:ℝ)] with t hc hU ht
  have hq : 0 ≤ M.quadraticAlong u G t := M.E₀_nonneg ht _ _
  have he : M.quadraticAlong u G t ≤ 2*B*T t^(-M.β) := by
    rw [mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hU (by norm_num))
  have hR : M.relativeError t (M.quadraticAlong u G t) ≤ A * T t ^ (-b) :=
    relative_decay hp ht hq (by positivity) he
  have hT := T_pos ht
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hR hc hq (by positivity)) hD
  have h2 : 0 ≤ T t * M.rateAlong u G t + 2*M.α * M.energyAlong u G t +
      D * (M.relativeError t (M.quadraticAlong u G t) * M.quadraticAlong u G t) :=
    rate_sharp hp ht (h.grad _ ht)
  linarith only [h1,h2]

theorem EnergyTrace.second_lower (h : M.EnergyTrace u G) (hp : M.p ≤ M.pc)
    (hz : Tendsto (fun t => dataNorm (1/2) (u t)) atTop (𝓝 0))
    (hpos : ∀ᶠ t in atTop, 0 < M.energyAlong u G t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, C * T t ^ (-(M.β/2)) ≤ M.energyAlong u G t := by
  obtain ⟨B,hB,hl⟩ := h.first_lower hp hz hpos
  have hG := ((h.gradient_zero hz).pow 2).const_mul M.α
  have hR := (M.relative_zero (h.quadratic_zero hz)).const_mul (2+M.β)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hG
  rw [mul_zero] at hR
  have hβ := M.β_pos
  refine lower_from_rate zero_lt_one (le_refl (0:ℝ)) h.ac h.deriv hpos ?_
  filter_upwards [h.late_comparison hp hz,hl,eventually_ge_atTop (0:ℝ),
    hG.eventually (gt_mem_nhds (by positivity : 0 < M.β/4 * B)),
    hR.eventually (gt_mem_nhds (by positivity : 0 < M.β/8))] with t hc hlow ht hg hr
  have hT := T_pos ht
  have hq : 0 ≤ M.quadraticAlong u G t := M.E₀_nonneg ht _ _
  have h1 := mul_le_mul_of_nonneg_right (le_of_lt hg) (rpow_nonneg hT.le (-(2*M.α)))
  have h2 := mul_le_mul_of_nonneg_right (le_of_lt hr) hq
  have h3 := mul_le_mul_of_nonneg_left hlow hβ.le
  have h4 := mul_le_mul_of_nonneg_left hc hβ.le
  have h5 : -M.α * (T t ^ (-(2*M.α)) * gradNorm (G t)^2) - (2+M.β) *
      (M.relativeError t (M.quadraticAlong u G t) * M.quadraticAlong u G t) ≤
      T t * M.rateAlong u G t := by
    rw [← neg_mul]
    exact rate_lower hp ht (h.grad _ ht)
  rw [zero_mul,add_zero]
  linarith only [h1,h2,h3,h4,h5]

end FLRW.Model
