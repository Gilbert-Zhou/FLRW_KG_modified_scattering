import FLRW.Flow.LogTime
import FLRW.Weak.SegmentVariation

/-! In (2.6) the forcing is a specific power of the reconstructed displacement. -/
noncomputable section
open Set Filter MeasureTheory Real
namespace FLRW.Model

variable {d : ℕ} {M : Model d} {s : ℝ} {u : Path d} {a : Amplitude d} {f : ℝ → RField d}

theorem AmplitudeOf.spectral (he : M.AmplitudeOf u a) (t : ℝ) (ht : 0 ≤ t) :
    M.Spectral t (a (ell t)) (M.v u t) := by
  have h := he (ell t) (ell_nonneg ht)
  rw [time_ell ht] at h
  exact ((linearAt_iff ht).mp h).2

theorem AmplitudeOf.paths (he : M.AmplitudeOf u a) (hs : 1/2 ≤ s) :
    (DataSpace d s).OnPath u ↔ (H d s 0).OnPath a := by
  rw [← M.v_onPath_iff s u, spectral_onPath_iff (a := fun t => a (ell t)) hs he.spectral]
  constructor
  · intro h
    refine (h.reparam time_cont.continuousOn (fun _ hy => time_nonneg hy)).congr ?_
    intro y _
    simp only [ell_time]
  · exact fun h => h.reparam ell_cont (fun _ ht => ell_nonneg ht)

theorem amplitudeOf_exists (M : Model d) (hs : 1/2 ≤ s) (hu : (DataSpace d s).OnPath u) :
    ∃ a : Amplitude d, (H d s 0).OnPath a ∧ M.AmplitudeOf u a := by
  obtain ⟨w,hw,he⟩ := M.amplitude_exists hs ((M.v_onPath_iff s u).mpr hu)
  refine ⟨fun y => w (time y),hw.reparam time_cont.continuousOn (fun _ hy => time_nonneg hy),?_⟩
  intro y hy
  exact (linearAt_iff (time_nonneg hy)).mpr
    ⟨InH.mono (hw.1 _ (time_nonneg hy)) hs le_rfl,he _ (time_nonneg hy)⟩

theorem AmplitudeOf.unique (he : M.AmplitudeOf u a) {b : Amplitude d}
    (he' : M.AmplitudeOf u b) : EqOn a b forwardTime :=
  fun _ hy => (he _ hy).unique_amp (he' _ hy) (time_nonneg hy)

def ForceOf (M : Model d) (u : Path d) (f : ℝ → RField d) : Prop :=
  ∀ y ≥ (0:ℝ), (f y : Space d → ℝ) =ᵐ[volume] fun x => M.N ((M.v u (time y)).1 x)

theorem ForceOf.unique (he : M.ForceOf u f) {g : ℝ → RField d}
    (he' : M.ForceOf u g) : EqOn f g forwardTime :=
  fun _ hy => Lp.ext ((he _ hy).trans (he' _ hy).symm)

theorem ForceOf.weighted (hf : M.ForceOf u f) :
    ForceSection (fun t x => M.lam * T t ^ (-M.β) * M.N x) (M.v u) (M.weightedForce f) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := hf (ell t) (ell_nonneg (le_of_lt ht))
  rw [time_ell (le_of_lt ht)] at h
  filter_upwards [Lp.coeFn_smul (M.physicalRate t) (f (ell t)),h] with x hx hN
  rw [weightedForce,hx,Pi.smul_apply,hN]
  rfl

def FlowIntegral (M : Model d) (a : Amplitude d) (f : ℝ → RField d) : Prop :=
  ∀ y ≥ (0:ℝ), (∫ z in (0:ℝ)..y, M.slope f z) = a y - a 0

theorem measurable_reduced (M : Model d) :
    Measurable (Function.uncurry (fun t x => M.lam * T t ^ (-M.β) * M.N x)) := by
  unfold Function.uncurry N T
  fun_prop

theorem weightedForce_cont (M : Model d) (hc : ContinuousOn f forwardTime) :
    ContinuousOn (M.weightedForce f) forwardTime :=
  M.physicalRate_cont.smul (hc.comp ell_cont (fun _ ht => ell_nonneg ht))

theorem source_weightedForce_cont (M : Model d) (hc : ContinuousOn f forwardTime) :
    ContinuousOn (fun t => M.source t (M.weightedForce f t)) forwardTime := by
  have hW := M.weightedForce_cont hc
  have hP : ContinuousOn (fun t => (t,M.weightedForce f t)) forwardTime :=
    continuousOn_id.prodMk hW
  have h := Continuous.comp_continuousOn M.source_joint hP
  exact h

theorem force_primitive_iff (hC : ContinuousOn (fun t => a (ell t)) forwardTime)
    (hc : ContinuousOn f forwardTime) :
    PrimitiveOn forwardTime (fun t => a (ell t)) (fun t => M.source t (M.weightedForce f t)) ↔
      M.FlowIntegral a f := by
  refine (primitive_log_iff hC (M.source_weightedForce_cont hc)).trans ?_
  simp only [slope_eq,ell_time,ell_zero,FlowIntegral]

theorem solves_iff_integral (hs : 1/2 ≤ s) (he : M.AmplitudeOf u a)
    (ha : (H d s 0).OnPath a) (hf : M.ForceOf u f)
    (hc : ContinuousOn f forwardTime) : M.Solves s u ↔ M.FlowIntegral a f := by
  have hu := (he.paths hs).mpr ha
  have hv := (M.v_onPath_iff s u).mpr hu
  have h₁ := real_continuousOn (data_onPath_fst hv) (by linarith)
  have h₂ := real_continuousOn (data_onPath_snd hv) (sub_nonneg.mpr hs)
  have hC := field_continuousOn (ha.reparam ell_cont (fun _ ht => ell_nonneg ht)) (by linarith)
  have hW : LocallyIntegrableOn (M.weightedForce f) forwardTime volume :=
    (M.weightedForce_cont hc).locallyIntegrableOn measurableSet_Ici
  have heq := weak_iff_primitive (M := M) (u := M.v u) (a := fun t => a (ell t))
    h₁ h₂ M.measurable_reduced hf.weighted hW he.spectral hC (M.source_local hW)
  exact (and_iff_right hu).trans ((M.rescale_iff M.lam u).trans
    (heq.trans (force_primitive_iff hC hc)))

end FLRW.Model
