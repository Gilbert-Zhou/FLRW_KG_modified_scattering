import FLRW.Weak.WeightedSource

/-! Signed Bochner primitives in the actual weighted Hilbert coordinates. -/
noncomputable section
open Set Filter MeasureTheory
namespace FLRW
variable {d : ℕ} {I J : Set ℝ} {s r : ℝ} {a g : Amplitude d}
  {hw : CoerciveWeight d s r} {x y : ℝ}

theorem LocalH.mono (h : LocalH hw I a) (hs : J ⊆ I) : LocalH hw J a :=
  ⟨h.1.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)),h.2.mono_set hs⟩

theorem LocalH.congr (h : LocalH hw I a) (hm : MeasurableSet I) (he : EqOn a g I) :
    LocalH hw I g := by
  constructor
  · filter_upwards [h.1,ae_restrict_mem hm] with t ht hI
    rw [← he hI]
    exact ht
  · intro t ht
    obtain ⟨S,hS,hi⟩ := h.2 t ht
    refine ⟨S ∩ I,inter_mem hS self_mem_nhdsWithin,?_⟩
    refine (hi.mono_set inter_subset_left).congr ?_
    filter_upwards [(ae_restrict_mem (μ := volume) hm).filter_mono
      (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))] with z hz
    rw [he hz]

theorem local_interval {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hI : OrdConnected I) (h : LocallyIntegrableOn f I volume) (hx : x ∈ I) (hy : y ∈ I) :
    IntervalIntegrable f volume x y :=
  intervalIntegrable_iff.mpr
    ((h.integrableOn_compact_subset (hI.uIcc_subset hx hy) isCompact_uIcc).mono_set
      uIoc_subset_uIcc)

theorem LocalH.integral (hg : LocalH hw I g) (hI : OrdConnected I) (hx : x ∈ I) (hy : y ∈ I) :
    (∫ t in x..y, g t) = synthesis hw (∫ t in x..y, hCoord hw (g t)) :=
  integral_hCoord hw (hg.1.filter_mono (ae_mono (Measure.restrict_mono
    (uIoc_subset_uIcc.trans (hI.uIcc_subset hx hy)) le_rfl))) (local_interval hI hg.2 hx hy)

theorem LocalH.integral_mem (hg : LocalH hw I g) (hI : OrdConnected I) (hx : x ∈ I) (hy : y ∈ I) :
    InH s r (∫ t in x..y, g t) := by
  rw [hg.integral hI hx hy,synthesis_apply]
  exact synthesise_mem _ _

theorem LocalH.integral_iff (hg : LocalH hw I g) (hI : OrdConnected I)
    (hx : x ∈ I) (hy : y ∈ I) {u v : CField d} (hu : InH s r u) (hv : InH s r v) :
    (∫ t in x..y, g t) = u - v ↔
      (∫ t in x..y, hCoord hw (g t)) = hCoord hw u - hCoord hw v := by
  rw [hg.integral hI hx hy,← (synthesis_injective hw).eq_iff
    (a := ∫ t in x..y, hCoord hw (g t)) (b := hCoord hw u - hCoord hw v),
    map_sub,hCoord_eq hw hu,hCoord_eq hw hv,synthesis_apply,synthesis_apply,
    synthesis_apply,synthesise_coord,synthesise_coord]

theorem weighted_primitive_iff (hI : OrdConnected I) (hcI : IsLocallyClosed I)
    (hg : LocalH hw I g) (ha : ∀ t ∈ I, InH s r (a t))
    (hc : ContinuousOn (fun t => hCoord hw (a t)) I) :
    PrimitiveOn I a g ↔
      PrimitiveOn I (fun t => hCoord hw (a t)) (fun t => hCoord hw (g t)) := by
  constructor
  · intro h
    exact ⟨hc,fun _ _ hx hy => local_interval hI hg.2 hx hy,
      fun x y hx hy => (hg.integral_iff hI hx hy (ha y hy) (ha x hx)).mp (h.eqn hx hy)⟩
  · intro h
    have hc' : ContinuousOn a I := by
      refine ((synthesis hw).continuous.comp_continuousOn hc).congr ?_
      intro t ht
      simp only [Function.comp_apply,hCoord_eq hw (ha t ht),synthesis_apply,synthesise_coord]
    exact ⟨hc',fun _ _ hx hy => local_interval hI (hg.low hcI) hx hy,
      fun x y hx hy => (hg.integral_iff hI hx hy (ha y hy) (ha x hx)).mpr (h.eqn hx hy)⟩

end FLRW
