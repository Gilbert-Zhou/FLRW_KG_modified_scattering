import FLRW.Linear.Tails

/-! Local domination at each parameter suffices for a moving integral limit. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace FLRW

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [FirstCountableTopology X]

theorem tail_continuousOn {f : X → ℝ → E} {A : Set X} {l : X → ℝ}
    (hl : ContinuousOn l A) (hp : ∀ x ∈ A, 0 ≤ l x)
    (hm : ∀ x ∈ A, AEStronglyMeasurable (f x) (volume.restrict (Ioi (0:ℝ))))
    (hc : ∀ y > (0:ℝ), ContinuousOn (fun x => f x y) A)
    (hb : ∀ x ∈ A, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) volume ∧
      ∀ᶠ z in 𝓝[A] x, ∀ y > (0:ℝ), ‖f z y‖ ≤ g y) :
    ContinuousOn (fun x => ∫ y in Ioi (l x), f x y) A := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun x => (Ioi (l x)).indicator (f x)
  have he (x : X) (hx : x ∈ A) :
      (∫ y, F x y ∂μ) = ∫ y in Ioi (l x), f x y := by
    unfold F μ
    rw [integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (hp x hx))]
  intro x hx
  obtain ⟨g,hg,hb'⟩ := hb x hx
  have ht : Tendsto (fun z => ∫ y, F z y ∂μ) (𝓝[A] x) (𝓝 (∫ y, F x y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hm z hz).indicator measurableSet_Ioi
    · filter_upwards [hb'] with z hz
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
      by_cases h : y ∈ Ioi (l z)
      · rw [show F z y = f z y from indicator_of_mem h _]
        exact hz y hy
      · rw [show F z y = 0 from indicator_of_notMem h _, norm_zero]
        exact (norm_nonneg _).trans (hz y hy)
    · have hne : ∀ᵐ y ∂μ, y ≠ l x :=
        by
          apply ae_restrict_of_ae
          rw [ae_iff]
          simp
      filter_upwards [hne, ae_restrict_mem (μ := volume)
        (measurableSet_Ioi (a := (0:ℝ)))] with y hy hy'
      rcases lt_or_gt_of_ne hy with h|h
      · have h0 : F x y = 0 := indicator_of_notMem (not_lt.mpr h.le) _
        rw [h0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(hl x hx).eventually_const_lt h] with z hz
        exact (indicator_of_notMem (show y ∉ Ioi (l z) from not_lt.mpr hz.le) (f z)).symm
      · rw [show F x y = f x y from indicator_of_mem h _]
        refine (hc y hy' x hx).congr' ?_
        filter_upwards [(hl x hx).eventually_lt_const h] with z hz
        exact (indicator_of_mem (show y ∈ Ioi (l z) from hz) (f z)).symm
  rw [he x hx] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact he z hz

end FLRW
