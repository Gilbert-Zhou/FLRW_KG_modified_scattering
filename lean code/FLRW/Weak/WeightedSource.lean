import FLRW.Weak.Source
import FLRW.Weak.WeightedCoordinate

/-! L¹ on compact intervals in the exact Sobolev order. The first condition
is a.e. membership. The integrand in the second condition is the Fourier
weight coordinate, taking values in a fixed Hilbert space. -/
noncomputable section
open Filter Set MeasureTheory
namespace FLRW
variable {d : ℕ} {s r : ℝ} {I : Set ℝ} {a : Amplitude d}

def LocalH (hw : CoerciveWeight d s r) (I : Set ℝ) (a : Amplitude d) : Prop :=
  (∀ᵐ t ∂volume.restrict I, InH s r (a t)) ∧
  LocallyIntegrableOn (fun t => hCoord hw (a t)) I volume

theorem LocalH.low {hw : CoerciveWeight d s r} (hI : IsLocallyClosed I)
    (h : LocalH hw I a) : LocallyIntegrableOn a I volume := by
  apply (locallyIntegrableOn_iff hI).mpr
  intro K hs hk
  have hi := (synthesis hw).integrable_comp (h.2.integrableOn_compact_subset hs hk)
  refine hi.congr ?_
  filter_upwards [h.1.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))] with t ht
  rw [hCoord_eq hw ht,synthesis_apply,synthesise_coord]

theorem LocalH.real_low {f : ℝ → RField d} {hw : CoerciveWeight d s r}
    (hI : IsLocallyClosed I) (h : LocalH hw I (fun t => complexify (f t))) :
    LocallyIntegrableOn f I volume := by
  simpa only [Function.comp_def,realPart_complexify] using
    realPart.locallyIntegrableOn_comp (h.low hI)

theorem Model.source_localH (M : Model d) (hs : 1/2 ≤ s) {f : ℝ → RField d}
    (h : LocalH (coerciveWeight_of_nonneg (sub_nonneg.mpr hs)) forwardTime
      (fun t => complexify (f t))) :
    LocalH (coerciveWeight_of_nonneg (show 0 ≤ s by linarith)) forwardTime
      (fun t => M.source t (f t)) := by
  have ha := M.source_local (h.real_low isClosed_Ici.isLocallyClosed)
  constructor
  · filter_upwards [h.1,ae_restrict_mem measurableSet_Ici] with t ht h0
    exact (M.source_gain h0 le_rfl ht).1
  · apply (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr
    intro K hK hk
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuousOn_id
    have hm := hCoord_meas (coerciveWeight_of_nonneg (s := s) (by linarith))
      (ha.integrableOn_compact_subset hK hk).aestronglyMeasurable
    refine ((h.2.integrableOn_compact_subset hK hk).norm.const_mul (M.backwardBound B)).mono'
      hm ?_
    filter_upwards [h.1.filter_mono (ae_mono (Measure.restrict_mono hK le_rfl)),
      ae_restrict_mem hk.measurableSet] with t ht hkt
    have htB : t ≤ B := (le_abs_self t).trans (hB t hkt)
    have hg := M.source_gain (hK hkt) htB ht
    rw [hCoord_norm _ hg.1,hCoord_norm _ ht]
    exact hg.2

end FLRW
