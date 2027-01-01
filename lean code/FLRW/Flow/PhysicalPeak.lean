import FLRW.Flow.Peak
import FLRW.Analysis.SupNorm
import FLRW.LongRange.PowerComparison

/-! Consequences of the uniform physical bounds of Theorem 1.3. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b η C δ : ℝ} {u : Path d} {W : CField d}

theorem supNorm_rescale (M : Model d) (u : Path d) {t : ℝ} (ht : 0 ≤ t) :
    supNorm (M.v u t).1 = T t ^ M.h * supNorm (u t).1 := by
  rw [v,rescale,supNorm_smul,abs_of_pos (rpow_pos_of_pos (T_pos ht) _)]

theorem bounded_unscale (M : Model d) (u : Path d) {t : ℝ} (ht : 0 ≤ t)
    (hb : Bounded (M.v u t).1) : Bounded (u t).1 := by
  have h := hb.smul (T t ^ M.h)⁻¹
  simpa only [v,rescale,inv_smul_smul₀ (rpow_pos_of_pos (T_pos ht) _).ne'] using h

theorem Rate.decay (hr : M.Rate s b η) (C : ℝ) :
    Tendsto (fun t => C * T t ^ (-M.ρ s b + 3*η)) atTop (𝓝 0) := by
  have h := (timePower_decay (by linarith [hr.1,hr.2] : 0 < M.ρ s b - 3*η)).const_mul C
  rw [mul_zero] at h
  rw [show -M.ρ s b + 3*η = -(M.ρ s b - 3*η) by ring]
  exact h

theorem PhysicalBounds.peak (h : M.PhysicalBounds s b η C δ u W)
    (hb : Suborder d s b) (hr : M.Rate s b η) (hne : W ≠ 0) :
    M.PeakLimit u W := by
  have hW := (h.1.bounded hb.1).1
  refine ⟨fun t ht => M.bounded_unscale u ht (h.2 _ ht).1,hW,hW.supNorm_pos hne,?_⟩
  let f := fun t => M.C₀ t (M.R (ell t) W)
  have hl : Tendsto (fun t => supNorm (f t)) atTop (𝓝 (supNorm W)) :=
    M.maxModulusLimit h.1 hb.1
  have hB := (hr.decay (C*δ)).const_mul (embeddingConst d b)
  rw [mul_zero] at hB
  have he : Tendsto (fun t => supNorm (M.v u t).1 - supNorm (f t)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    obtain ⟨hv,_,hh⟩ := h.2 t ht
    have hb0 : 0 ≤ b := by linarith [M.d_pos,hb.1]
    have ha := (hh b ⟨hb0,le_rfl⟩).1
    have hd := ha.1.bounded hb.1
    have hf : Bounded (f t) := (M.free_bounded t ((M.R_bounded _ _).mpr hW)).1
    rw [Real.norm_eq_abs]
    exact (hv.abs_sub hf).trans (hd.1.of_complexify.2.trans
      (hd.2.trans (mul_le_mul_of_nonneg_left ha.2 (embeddingConst_nonneg _ _))))
  have ht := he.add hl
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t hpos
  rw [sub_add_cancel,M.supNorm_rescale _ hpos]

theorem PhysicalBounds.zprofile (h : M.PhysicalBounds s b η C δ u W)
    (hb : Suborder d s b) (hr : M.Rate s b η) : M.Zprofile u W := by
  have hb0 : 0 ≤ b := by linarith [M.d_pos,hb.1]
  have hρ := M.ρ_anti (lt_of_le_of_lt hb0 hb.2) hb0
  have h0 : M.Rate s 0 η := ⟨hr.1,by linarith [hr.2]⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h0.decay (C*δ))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have he := ((h.2 t ht).2.2 0 ⟨le_rfl,hb0⟩).2 (by linarith [hb.1,hb.2,M.d_ge])
  simpa only [hNorm_basic] using he.2

end FLRW.Model
