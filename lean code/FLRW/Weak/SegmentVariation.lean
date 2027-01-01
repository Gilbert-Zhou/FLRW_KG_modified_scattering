import FLRW.Weak.SegmentIntegrated

/-! Proposition 2.3 of the formalization manuscript. Both time orientations
are included, with arbitrary integrable real L²-valued forcing of the right order. -/
noncomputable section
open Set MeasureTheory Filter
namespace FLRW.Model
variable {d : ℕ} {l b s : ℝ} {u : Path d} {f : ℝ → RField d} {M : Model d}
  {I : Set ℝ} {a : Amplitude d}

theorem Integrated.cut (h : M.Integrated I u f)
    (hI : OrdConnected I) (hp : I ⊆ forwardTime) (hm : MeasurableSet I)
    (h₁ : ContinuousOn (fun t => (u t).1) I)
    (h₂ : ContinuousOn (fun t => (u t).2) I)
    (hi : LocallyIntegrableOn f I volume) (N : ℕ) : M.CutEquation I u f N := by
  have hV : PrimitiveOn I (fun t => (u t).1) (fun t => (u t).2) :=
    ⟨h₁,fun _ _ hx hy => (h₂.mono (hI.uIcc_subset hx hy)).intervalIntegrable,
      fun _ _ hx hy => (h hx hy).1⟩
  have hX : LocallyIntegrableOn (fun t => M.speedSq t • (u t).1) I volume :=
    ((M.speedSq_cont.mono hp).smul h₁).locallyIntegrableOn hm
  have hZ : LocallyIntegrableOn (fun t => f t - M.potential t • (u t).1) I volume :=
    hi.sub (((M.potential_cont.mono hp).smul h₁).locallyIntegrableOn hm)
  apply (M.cutEquation_iff hI hp u f N).mpr
  apply (hV.map (cutU N)).add
  refine ⟨(cutV N).continuous.comp_continuousOn h₂,?_,?_⟩
  · intro x y hx hy
    exact (interval_map (cutD N) (local_interval hI hX hx hy)).add
      (interval_map (cutV N) (local_interval hI hZ hx hy))
  · intro x y hx hy
    have ix := local_interval hI hX hx hy
    have iz := local_interval hI hZ hx hy
    rw [intervalIntegral.integral_add (interval_map (cutD N) ix) (interval_map (cutV N) iz),
      (cutD N).intervalIntegral_comp_comm ix,(cutV N).intervalIntegral_comp_comm iz,
      cutD_lap N _ _ (h hx hy).2,map_sub,map_sub,sub_add_cancel]

theorem segment_variation_iff (hl : 0 ≤ l) (hb : l ≤ b) (hs : 1/2 ≤ s)
    (h₁ : ContinuousOn (fun t => (u t).1) (Icc l b))
    (h₂ : ContinuousOn (fun t => (u t).2) (Icc l b))
    (ha : (H d s 0).OnPath a) (he : ∀ t ∈ Icc l b, M.Spectral t (a t) (u t))
    (hi : LocalH (coerciveWeight_of_nonneg (sub_nonneg.mpr hs)) (Icc l b)
      (fun t => complexify (f t))) :
    let w := coerciveWeight_of_nonneg (d := d) (show 0 ≤ s by linarith)
    M.SegmentWeak l b u f ↔
      PrimitiveOn (Icc l b) (fun t => hCoord w (a t)) (fun t => hCoord w (M.source t (f t))) := by
  have hp : Icc l b ⊆ forwardTime := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hl)
  have hf := hi.real_low isClosed_Icc.isLocallyClosed
  have hg := M.source_on_compact hs isCompact_Icc hp hi
  have hc := (field_continuousOn ha (by linarith)).mono hp
  have heq := all_cut_variation ordConnected_Icc hp he hc (f := f)
    (fun _ _ hx hy => local_interval ordConnected_Icc (hg.low isClosed_Icc.isLocallyClosed) hx hy)
  exact (Iff.trans (b := ∀ N, M.CutEquation (Icc l b) u f N)
    ⟨fun h => (h.integrated hl hb h₁ h₂ hf).cut ordConnected_Icc hp measurableSet_Icc h₁ h₂ hf,
     fun h => (integrated_of_cut ordConnected_Icc hp h₁ h₂
       (fun _ _ hx hy => local_interval ordConnected_Icc hf hx hy) h).segment_weak hl hb h₁ h₂ hf⟩
    (heq.trans (weighted_primitive_iff ordConnected_Icc isClosed_Icc.isLocallyClosed hg
      (fun t ht => ha.1 t (hp ht)) ((continuous_hCoord _ ha).mono hp))))

theorem source_linearAt (M : Model d) {t : ℝ} (ht : 0 ≤ t) (F : RField d) :
    M.LinearAt t (M.source t F) (0,F) := by
  have he := M.source_spec ht F
  exact (linearAt_iff ht).mpr ⟨(he.iff_data ht).mp
    (inData_force (by rw [sub_self]; exact inH_basic _)),he⟩

theorem duhamelIff (M : Model d) (hl : 0 ≤ l) (hb : l ≤ b) (hs : 1/2 ≤ s)
    (hu : (DataSpace d s).OnTimeSet (Icc l b) u)
    (hi : LocalH (coerciveWeight_of_nonneg (sub_nonneg.mpr hs)) (Icc l b)
      (fun t => complexify (f t))) :
    let w := coerciveWeight_of_nonneg (d := d) (show 0 ≤ s by linarith)
    ∃ a : Amplitude d, (H d s 0).OnTimeSet (Icc l b) a ∧
      (∀ t ∈ Icc l b, M.LinearAt t (a t) (u t) ∧ M.LinearAt t (M.source t (f t)) (0,f t)) ∧
      LocalH w (Icc l b) (fun t => M.source t (f t)) ∧
      (M.SegmentWeak l b u f ↔
       ∀ x ∈ Icc l b, ∀ y ∈ Icc l b,
        a y = a x + (∫ t in x..y, M.source t (f t)) ∧
        hCoord w (a y) = hCoord w (a x) + ∫ t in x..y, hCoord w (M.source t (f t))) := by
  intro w
  have hp : Icc l b ⊆ forwardTime := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hl)
  obtain ⟨h₁,h₂,a,ha,he⟩ := M.segment_amplitude hs hl hb hu
  have hg := M.source_on_compact hs isCompact_Icc hp hi
  have hmem (t : ℝ) (ht : t ∈ Icc l b) : InH s 0 (a t) := ha.1 t (hp ht)
  refine ⟨a,⟨hmem,fun t ht => (ha.2 t (hp ht)).mono_left (nhdsWithin_mono _ hp)⟩,
    fun t ht => ⟨(linearAt_iff (hp ht)).mpr ⟨(hmem t ht).mono hs le_rfl,he t ht⟩,
      M.source_linearAt (hp ht) _⟩,hg,?_⟩
  refine Iff.trans (segment_variation_iff hl hb hs h₁ h₂ ha he hi) ?_
  constructor
  · intro h x hx y hy
    have e := h.eqn hx hy
    have e' := (hg.integral_iff ordConnected_Icc hx hy (hmem y hy) (hmem x hx)).mpr e
    exact ⟨by rw [e',add_sub_cancel],by rw [e,add_sub_cancel]⟩
  · intro h
    refine ⟨(continuous_hCoord w ha).mono hp,
      fun _ _ hx hy => local_interval ordConnected_Icc hg.2 hx hy,?_⟩
    intro x y hx hy
    exact eq_sub_of_add_eq' (h x hx y hy).2.symm

end FLRW.Model
