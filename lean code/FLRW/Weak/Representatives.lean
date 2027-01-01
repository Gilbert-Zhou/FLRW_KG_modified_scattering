import FLRW.Weak.TimeAverage
import PDE.Analysis.MeasureTheory.Lp.JointRepresentative.Trajectory

/-! Time slices of L²-valued paths, with local spacetime integrability on the open future. -/
noncomputable section
open Set MeasureTheory Filter
namespace FLRW
variable {d : ℕ} {u : Path d} {F : ℝ → ℝ → ℝ} {f : ℝ → RField d}

theorem section_of_cont (hc : ContinuousOn f forwardTime) :
    ∃ U : ST d → ℝ, Measurable U ∧ SectionRep f U := by
  let g := fun t => f (max t 0)
  have hg : Continuous g := hc.comp_continuous (continuous_id.max continuous_const)
    (fun t => le_max_right t 0)
  obtain ⟨U,hU,he⟩ := hg.stronglyMeasurable.exists_stronglyMeasurable_jointLpRepresentative
  have hi : LocallyIntegrable U volume := by
    rw [Measure.volume_eq_prod]
    exact hg.locallyIntegrable_jointLpRepresentative hU.measurable he
  refine ⟨U,hU.measurable,hU.aestronglyMeasurable,hi.locallyIntegrableOn _,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [g,max_eq_left ((show 0 < t from ht).le)] using he t

theorem section_of_local {U : ST d → ℝ} (hm : Measurable U)
    (hi : LocallyIntegrableOn f forwardTime volume)
    (he : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), (fun x => U (t,x)) =ᵐ[volume] f t) :
    SectionRep f U := by
  refine ⟨hm.aestronglyMeasurable, (locallyIntegrableOn_iff (future_open d).isLocallyClosed).mpr ?_,he⟩
  intro K hsub hk
  let A := Prod.fst '' K
  let B := Prod.snd '' K
  have hA : IsCompact A := hk.image continuous_fst
  have hB : IsCompact B := hk.image continuous_snd
  have hs : A ⊆ Ioi (0:ℝ) := image_subset_iff.mpr fun z hz => hsub hz
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_ne_top
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_ne_top
  have h := (hi.integrableOn_compact_subset (hs.trans Ioi_subset_Ici_self) hA).integrable_jointLpRepresentative
    (volume.restrict B) Measure.restrict_le_self hm
    (he.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)))
  rw [Measure.prod_restrict] at h
  rw [Measure.volume_eq_prod]
  exact IntegrableOn.mono_set h fun z hz => ⟨⟨z,hz,rfl⟩,⟨z,hz,rfl⟩⟩

theorem force_section_rep {U : ST d → ℝ} (hm : Measurable U)
    (hU : SectionRep (fun t => (u t).1) U) (hF : Measurable (Function.uncurry F))
    (hf : ForceSection F u f) (hi : LocallyIntegrableOn f forwardTime volume) :
    SectionRep f (fun z => F z.1 (U z)) := by
  apply section_of_local (hF.comp (measurable_fst.prodMk hm)) hi
  filter_upwards [hU.2.2,hf] with t ht he
  filter_upwards [ht,he] with x hx hy
  change F t (U (t,x)) = f t x
  rw [hx,hy]

end FLRW
