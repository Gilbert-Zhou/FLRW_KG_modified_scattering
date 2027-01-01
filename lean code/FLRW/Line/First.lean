import FLRW.Line.Interpolation

/-! Integrated interpolation of first derivatives for S ≥ 2. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {i : Fin d} {f g b : Space d → E} {M q : ℝ}

theorem LineDeriv.first_of_second
    (h : LineDeriv i f g) (hg : Continuous g) (h' : LineDeriv i g b)
    (hb : Continuous b) (hf : ∀ x, ‖f x‖ ≤ M) (hq : 1 < q)
    (hi : Integrable (fun x => ‖b x‖^q)) :
    Integrable (fun x => ‖g x‖^(2*q)) ∧
    (∫ x, ‖g x‖^(2*q)) ≤ (16*M)^q * (maxCost q * ∫ x, ‖b x‖^q) := by
  obtain ⟨ha,hI,hJ⟩ := maxAlong_strong i hb.measurable hq hi
  have hm := (norm_nonneg _).trans (hf 0)
  have hp := zero_lt_one.trans hq
  have hl : ∀ᵐ x ∂volume, ‖g x‖^(2*q) ≤ (16*M)^q * maxAlong i b x ^ q := by
    filter_upwards [ha] with x hx
    have he := Real.rpow_le_rpow (sq_nonneg _) (h.interpolate hg h' hb hf hx) hp.le
    rw [← Real.rpow_natCast_mul (norm_nonneg _),
      Real.mul_rpow (by positivity) (maxAlong_nonneg _ _ _)] at he
    norm_num at he
    exact he
  have hB := hI.const_mul ((16*M)^q)
  have hg' : Integrable (fun x => ‖g x‖^(2*q)) := by
    refine hB.mono' ((hg.norm.rpow_const (fun _ => Or.inr (by positivity))).aestronglyMeasurable) ?_
    filter_upwards [hl] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hx
  refine ⟨hg',(integral_mono_ae hg' hB hl).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hJ (by positivity)

end FLRW
