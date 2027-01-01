import FLRW.Line.Square

/-! Cauchy–Schwarz for the remainder on a finite segment. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eLpNorm_sq {g : X → E} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ t, ‖g t‖ ^ 2 ∂μ := by
  have he := lp_two_sq (hg.toLp g)
  rw [Lp.norm_toLp] at he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [hg.coeFn_toLp] with t ht
  rw [ht]

theorem integral_norm_cauchy [IsFiniteMeasure μ] {g : X → E} (hg : MemLp g 2 μ) :
    (∫ t, ‖g t‖ ∂μ)^2 ≤ μ.real univ * ∫ t, ‖g t‖^2 ∂μ := by
  have hi : MemLp (fun _ : X => (1:ℝ)) 2 μ := memLp_const 1
  have h := integral_mul_norm_le hi hg
  simp only [one_mul] at h
  refine (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow,eLpNorm_sq hi,eLpNorm_sq hg]
  simp

theorem integral_norm_segment {g : ℝ → E} (hg : Continuous g) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Ioc 0 r, ‖g t‖)^2 ≤ r * ∫ t in Ioc 0 r, ‖g t‖^2 := by
  have hm : MemLp g 2 (volume.restrict (Ioc 0 r)) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
      ((hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have he := integral_norm_cauchy hm
  rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hr] at he
  exact he

end FLRW
