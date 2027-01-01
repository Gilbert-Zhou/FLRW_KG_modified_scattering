import FLRW.LongRange.RelativeError

/-! Consequences of the strong comparison once the linear comparison is zero. -/
noncomputable section
open Real MeasureTheory Filter Topology Set
namespace FLRW

variable {d : ℕ} {u : Path d} {G : ℝ → Fin d → CField d} {M : Model d}

theorem dataNorm_energy (D : Data d) :
    dataNorm (1/2) D = hNorm 1 0 (complexify D.1) + ‖D.2‖ := by
  norm_num [dataNorm]

theorem dataNorm_controls (D : Data d) (h : InData (1/2) D) :
    ‖D.1‖ + ‖D.2‖ ≤ dataNorm (1/2) D := by
  rw [dataNorm_energy]
  have h1 : InH 1 0 (complexify D.1) := by
    convert h.1 using 1
    norm_num
  simpa only [norm_complexify] using add_le_add_left (norm_le_hNorm h1 zero_le_one) ‖D.2‖

namespace Model

theorem EnergyTrace.grad_control (h : M.EnergyTrace u G) {t : ℝ} (ht : 0 ≤ t) :
    ‖(u t).1‖ ≤ dataNorm (1/2) (u t) ∧ gradNorm (G t) ≤ dataNorm (1/2) (u t) ∧
    ‖(u t).2‖ ≤ dataNorm (1/2) (u t) := by
  have he := (h.grad _ ht).energy
  rw [norm_complexify] at he
  rw [dataNorm_energy]
  exact ⟨(le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _))
    (hNorm_nonneg _ _ _)).trans (le_add_of_nonneg_right (norm_nonneg _)),
    (le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_left (sq_nonneg _))
    (hNorm_nonneg _ _ _)).trans (le_add_of_nonneg_right (norm_nonneg _)),
    le_add_of_nonneg_left (hNorm_nonneg _ _ _)⟩

theorem EnergyTrace.gradient_zero (h : M.EnergyTrace u G)
    (hz : Tendsto (fun t => dataNorm (1/2) (u t)) atTop (𝓝 0)) :
    Tendsto (fun t => gradNorm (G t)) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun t => show 0 ≤ gradNorm (G t) from sqrt_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (h.grad_control ht).2.1

theorem EnergyTrace.quadratic_zero (h : M.EnergyTrace u G)
    (hz : Tendsto (fun t => dataNorm (1/2) (u t)) atTop (𝓝 0)) :
    Tendsto (M.quadraticAlong u G) atTop (𝓝 0) := by
  have lim := (hz.pow 2).const_mul (2+M.m^2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact M.E₀_nonneg ht _ _
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  obtain ⟨h₁,hg,h₂⟩ := h.grad_control ht
  have hN := dataNorm_nonneg (1/2) (u t)
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (sq_nonneg M.m)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  have h3 := (mul_le_of_le_one_left (sq_nonneg _) (M.speedSq_le_one ht)).trans
    (pow_le_pow_left₀ (show 0 ≤ gradNorm (G t) from sqrt_nonneg _) hg 2)
  unfold quadraticAlong E₀
  linarith [mul_nonneg (sq_nonneg M.m) (sq_nonneg (dataNorm (1/2) (u t))),
    sq_nonneg (dataNorm (1/2) (u t))]

theorem EnergyTrace.energy_zero (h : M.EnergyTrace u G) (hp : M.p ≤ M.pc)
    (hz : Tendsto (fun t => dataNorm (1/2) (u t)) atTop (𝓝 0)) :
    Tendsto (M.energyAlong u G) atTop (𝓝 0) := by
  have hq := h.quadratic_zero hz
  have h0 : Tendsto (fun t => M.energyAlong u G t - M.quadraticAlong u G t) atTop (𝓝 0) := by
    have hl := (M.relative_zero hq).mul hq
    rw [mul_zero] at hl
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact energy_relative hp ht (h.grad _ ht)
  simpa only [sub_add_cancel,add_zero] using h0.add hq

theorem EnergyTrace.late_comparison (h : M.EnergyTrace u G) (hp : M.p ≤ M.pc)
    (hz : Tendsto (fun t => dataNorm (1/2) (u t)) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, M.quadraticAlong u G t ≤ 2 * M.energyAlong u G t := by
  have hr := M.relative_zero (h.quadratic_zero hz)
  filter_upwards [eventually_ge_atTop (0:ℝ),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht hr'
  have h₁ := (abs_le.mp (energy_relative hp ht (h.grad _ ht))).1
  have h₂ := mul_le_mul_of_nonneg_right (le_of_lt hr') (M.E₀_nonneg ht (u t) (gradNorm (G t)))
  unfold quadraticAlong energyAlong at *
  linarith

end Model
end FLRW
