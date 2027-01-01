import FLRW.Analysis.Representation

/-! Supremum norm on bounded L² classes. All applications include the
essential boundedness hypotheses needed for real-valued seminorms. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
  {u v : Lp E 2 (volume : Measure (Space d))} {C : ℝ}

theorem Bounded.supNorm_pos (hu : Bounded u) (h : u ≠ 0) : 0 < supNorm u := by
  by_contra! he
  apply h
  apply Lp.ext
  filter_upwards [hu.ae_le] with x hx
  simp [norm_le_zero_iff.mp (hx.trans he)]

theorem Bounded.add (hu : Bounded u) (hv : Bounded v) :
    Bounded (u+v) ∧ supNorm (u+v) ≤ supNorm u + supNorm v := by
  apply bounded_of_ae _ (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _))
  filter_upwards [hu.ae_le,hv.ae_le,Lp.coeFn_add u v] with x hx hy he
  rw [he,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem Bounded.sub (hu : Bounded u) (hv : Bounded v) :
    Bounded (u-v) ∧ supNorm (u-v) ≤ supNorm u + supNorm v := by
  apply bounded_of_ae _ (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _))
  filter_upwards [hu.ae_le,hv.ae_le,Lp.coeFn_sub u v] with x hx hy he
  rw [he,Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

theorem Bounded.abs_sub (hu : Bounded u) (hv : Bounded v) :
    |supNorm u - supNorm v| ≤ supNorm (u-v) := by
  have h := (hu.sub hv).1
  have h1 := (h.add hv).2
  have h2 := (hu.sub h).2
  rw [sub_add_cancel] at h1
  rw [sub_sub_cancel] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Bounded.smul [NormedSpace ℝ E] (hu : Bounded u) (c : ℝ) : Bounded (c • u) := by
  apply (hu.const_smul c).mono (Lp.aestronglyMeasurable _)
  filter_upwards [Lp.coeFn_smul c u] with x hx
  rw [hx]

theorem supNorm_smul [NormedSpace ℝ E] (c : ℝ) (u : Lp E 2 (volume : Measure (Space d))) :
    supNorm (c • u) = |c| * supNorm u := by
  unfold supNorm
  rw [eLpNorm_congr_ae (Lp.coeFn_smul c u),eLpNorm_const_smul,ENNReal.toReal_mul,
    toReal_eNorm,Real.norm_eq_abs]

theorem Bounded.of_complexify {u : RField d} (h : Bounded (complexify u)) :
    Bounded u ∧ supNorm u ≤ supNorm (complexify u) := by
  refine bounded_of_ae ?_ (supNorm_nonneg _)
  filter_upwards [h.ae_le,complexify_ae u] with x hx he
  simpa only [he,Complex.norm_real] using hx

end FLRW
