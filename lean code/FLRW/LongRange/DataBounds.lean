import FLRW.LongRange.Comparison

/-! Uniform bounds on the data in both comparison regimes. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {u w : Path d} {M : Model d}

theorem LateBound.observe {v : ℝ → RField d} (hv : LateBound v) (p : RField d) :
    LateBound (fun t => inner ℝ p (v t)) := by
  obtain ⟨C,hC⟩ := hv
  refine ⟨‖p‖*C,?_⟩
  filter_upwards [hC] with t ht
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

namespace Model

theorem D₀_norm (M : Model d) (t : ℝ) (B : CField d) : ‖M.D₀ t B‖ ≤ M.m * ‖B‖ := by
  rw [D₀,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos M.mass]
  apply mul_le_mul_of_nonneg_left _ M.mass.le
  exact (norm_imagPart_le _).trans_eq (by rw [norm_smul,M.carrier_norm,one_mul])

theorem Linear.late_bounds (h : M.Linear (1/2) w) :
    LateBound (fun t => (w t).1) ∧ LateBound (fun t => (w t).2) := by
  obtain ⟨B,hB,hs⟩ := h.constant_spectral le_rfl
  constructor
  · refine ⟨√M.energyBound * ‖B‖,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (hs _ ht).position_L2 ht
  · have hb : InH (0+1/2) 0 B := by rwa [zero_add]
    have hd := ((timePower_decay (mul_pos M.ν_pos (by norm_num : (0:ℝ)<1/2))).const_mul
      (√2*M.velConstant)).mul_const (hNorm (1/2) 0 B)
    rw [mul_zero,zero_mul] at hd
    refine ⟨1 + M.m * ‖B‖,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ),hd.eventually (gt_mem_nhds zero_lt_one)] with t ht he
    have hv := ((hs _ ht).velocity_estimate ht le_rfl (by norm_num) hb).2
    simp only [zero_add,hNorm_basic,norm_complexify,neg_mul] at hv
    have hvel := hv.trans (le_of_lt he)
    simpa only [sub_add_cancel] using (norm_add_le ((w t).2 - M.D₀ t B) (M.D₀ t B)).trans
      (add_le_add hvel (M.D₀_norm t B))

theorem LongComparison.late_bounds (hc : M.LongComparison u w)
    (hu : M.EnergySolution u) (hw : M.Linear (1/2) w) :
    LateBound (fun t => (u t).1) ∧ LateBound (fun t => (u t).2) := by
  have h := hc.weak hu hw
  have h₁ : LateBound (fun t => (u t).1 - (w t).1) := by
    apply LateBound.of_zero
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h.position
  have h₂ : LateBound (fun t => (u t).2 - (w t).2) := by
    apply LateBound.of_zero
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h.velocity
  constructor
  · simpa only [sub_add_cancel] using h₁.add hw.late_bounds.1
  · simpa only [sub_add_cancel] using h₂.add hw.late_bounds.2

end Model
end FLRW
