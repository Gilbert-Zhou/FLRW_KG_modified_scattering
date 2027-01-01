import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Holder

/-! Fubini on the ordered triangle for Banach-valued integrable factors. -/
noncomputable section
open MeasureTheory Set intervalIntegral
namespace FLRW

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {a b : ℝ} {f : ℝ → E} {g : ℝ → F}

theorem triangle_bilin (B : E →L[ℝ] F →L[ℝ] G) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b, B (∫ s in a..t, f s) (g t)) =
      ∫ s in a..b, B (f s) (∫ t in s..b, g t) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have h1 : Integrable f μ := hf.1
  have h2 : Integrable g μ := hg.1
  have h : Integrable (fun z => B (f z.1) (g z.2)) (μ.prod μ) :=
    h1.op_fst_snd (by fun_prop) ⟨‖B‖, B.le_opNorm₂⟩ h2
  let k := fun s t : ℝ => if s ≤ t then B (f s) (g t) else 0
  have hk : Integrable (Function.uncurry k) (μ.prod μ) := by
    exact h.indicator (measurableSet_le measurable_fst measurable_snd)
  rw [integral_of_le hab,integral_of_le hab]
  refine Eq.trans ?_ ((integral_integral_swap (f := k) hk).symm.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hsub : Ioc a t ⊆ Ioc a b := Ioc_subset_Ioc_right ht.2
    have he : Ioc a b ∩ Iic t = Ioc a t := by
      ext s
      simp only [mem_inter_iff, mem_Ioc,mem_Iic]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩⟩
    change B.flip (g t) (∫ s in a..t, f s) =
      ∫ s in Ioc a b, (Iic t).indicator (fun x => B (f x) (g t)) s
    rw [integral_of_le ht.1.le,setIntegral_indicator measurableSet_Iic,he,
      ← (B.flip (g t)).integral_comp_comm (hf.1.mono_set hsub)]
    rfl
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hsub : Ioc s b ⊆ Ioc a b := Ioc_subset_Ioc_left hs.1.le
    have he : Ioc a b ∩ Ici s = Icc s b := by
      ext t
      simp only [mem_inter_iff,mem_Ioc,mem_Ici,mem_Icc]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans_le h.1,h.2⟩,h.1⟩⟩
    change (∫ t in Ioc a b, (Ici s).indicator (fun y => B (f s) (g y)) t) =
      B (f s) (∫ t in s..b, g t)
    rw [setIntegral_indicator measurableSet_Ici,he,integral_Icc_eq_integral_Ioc,
      integral_of_le hs.2, (B (f s)).integral_comp_comm (hg.1.mono_set hsub)]

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem interval_bilin_left (B : E →L[ℝ] F →L[ℝ] G)
    (hf : ContinuousOn f (uIcc a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => B (f t) (g t)) volume a b := by
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf
  rw [intervalIntegrable_iff]
  refine B.integrable_of_bilin_of_bdd_left K
    ((hf.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc) ?_ hg.def'
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  exact hK t (uIoc_subset_uIcc ht)

end FLRW
