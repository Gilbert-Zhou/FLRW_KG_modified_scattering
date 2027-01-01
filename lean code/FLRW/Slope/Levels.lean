import FLRW.Slope.Union

/-! Positive levels have finite endpoints even for noncompact L² representatives. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {g f : ℝ → ℝ} {q β c : ℝ}

lemma exists_small (hi : Integrable (fun x => (f x)^2)) {s : Set ℝ}
    (hs : MeasurableSet s) (hm : volume s = ⊤) (hc : 0 < c) :
    ∃ x ∈ s, f x ≤ c := by
  by_contra! h
  have ht : IntegrableOn (fun _ => c^2) s := by
    refine hi.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hc.le (h _ ht).le _
  rcases (integrableOn_const_iff (C := c^2)).mp ht with hz | hu
  · exact (pow_pos hc 2).ne' (enorm_eq_zero.mp hz)
  exact hu.ne hm

lemma finite_cover (hf : Continuous f) (hi : Integrable (fun x => (f x)^2))
    (hc : 0 < c) : {x | c < f x} ⊆ finitePart (fun x => f x-c) := by
  intro x hx
  change c < f x at hx
  obtain ⟨u,hu,hf1⟩ := exists_small hi (s := Iic x) measurableSet_Iic volume_Iic hc
  obtain ⟨v,hv,hf2⟩ := exists_small hi (s := Ici x) measurableSet_Ici volume_Ici hc
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc (mem_Iic.mp hu) hf.continuousOn
    (show c ∈ Icc (f u) (f x) from ⟨hf1,hx.le⟩)
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' (mem_Ici.mp hv) hf.continuousOn
    (show c ∈ Icc (f v) (f x) from ⟨hf2,hx.le⟩)
  obtain ⟨p,hp,h⟩ := covered (f := fun x => f x-c) (hf.sub continuous_const)
    (sub_pos.mpr hx).ne' ha.2 (sub_eq_zero.mpr ha') hb.1 (sub_eq_zero.mpr hb')
  exact mem_iUnion₂.mpr ⟨p,hp,h⟩

lemma on_level (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hi : Integrable (fun x => (f x)^2))
    (hq : 1 ≤ q) (hβ : 0 ≤ β) (hb : β < 1) (hc : 0 < c) :
    (∫⁻ x in {x | c < f x}, ENNReal.ofReal (density q β |f x| |g x|)) ≤
      ENNReal.ofReal (lineCost q β) * lineEnergy g q β := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine le_trans ?_ (on_union (f := fun x => f x - c) (fun x => (hd x).sub_const c) hg hq hβ hb)
  refine le_trans ?_ (lintegral_mono_set (finite_cover hf hi hc))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hf.measurable
    (f := fun _ => c))] with x hx
  change c < f x at hx
  rw [abs_of_pos (hc.trans hx),abs_of_pos (sub_pos.mpr hx)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos (sub_pos.mpr hx) (sub_le_self _ hc.le) (neg_nonpos.mpr hβ))
    (rpow_nonneg (abs_nonneg _) _))

end FLRW.Slope
