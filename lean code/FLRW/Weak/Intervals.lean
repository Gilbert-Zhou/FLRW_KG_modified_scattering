import FLRW.Weak.WeightedVariation

/-! Continuity in the stated norm on an arbitrary closed subinterval. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FLRW

variable {d : ℕ} {s l b : ℝ} {u : Path d} {a : Amplitude d} {M : Model d}

def Domain.OnTimeSet {X : Type*} (A : Domain X) (I : Set ℝ) (v : ℝ → X) : Prop :=
  (∀ t ∈ I, v t ∈ A.carrier) ∧
    ∀ t ∈ I, Tendsto (fun z => A.dist (v z) (v t)) (𝓝[I] t) (𝓝 0)

def clampTime (l b t : ℝ) : ℝ := min (max t l) b

theorem clampTime_cont (l b : ℝ) : Continuous (clampTime l b) :=
  (continuous_id.max continuous_const).min continuous_const

theorem clampTime_mem (hlb : l ≤ b) (t : ℝ) : clampTime l b t ∈ Icc l b :=
  ⟨le_min (le_max_right t l) hlb,min_le_right _ _⟩

theorem clampTime_fixed {t : ℝ} (ht : t ∈ Icc l b) : clampTime l b t = t :=
  by rw [clampTime,max_eq_left ht.1,min_eq_left ht.2]

theorem Domain.OnTimeSet.clamp {X : Type*} {A : Domain X} {v : ℝ → X}
    (h : A.OnTimeSet (Icc l b) v) (hlb : l ≤ b) :
    A.OnPath (fun y => v (clampTime l b y)) := by
  refine ⟨fun y _ => h.1 _ (clampTime_mem hlb y),?_⟩
  intro t _
  have he : Tendsto (clampTime l b) (𝓝[forwardTime] t)
      (𝓝[Icc l b] (clampTime l b t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(clampTime_cont l b).continuousWithinAt,
      .of_forall (clampTime_mem hlb)⟩
  exact (h.2 _ (clampTime_mem hlb t)).comp he

theorem Model.amplitude_exists (M : Model d) (hs : 1/2 ≤ s) (hu : (DataSpace d s).OnPath u) :
    ∃ a : Amplitude d, (H d s 0).OnPath a ∧ ∀ y ≥ (0:ℝ), M.Spectral y (a y) (u y) := by
  let a : Amplitude d := fun y => M.dataAmplitude (le_max_right y 0)
    ((show InData s (u (max y 0)) from hu.1 _ (le_max_right y 0)).weaken hs)
  have h : ∀ y ≥ (0:ℝ), M.Spectral y (a y) (u y) := by
    intro y hy
    have he : M.Spectral (max y 0) (a y) (u (max y 0)) := M.dataAmplitude_spec _ _
    rwa [max_eq_left hy] at he
  exact ⟨a,Model.spectral_onPath_backward hs h hu,h⟩

theorem Model.segment_amplitude (M : Model d) (hs : 1/2 ≤ s) (hl : 0 ≤ l) (hlb : l ≤ b)
    (hu : (DataSpace d s).OnTimeSet (Icc l b) u) :
    ContinuousOn (fun t => (u t).1) (Icc l b) ∧
    ContinuousOn (fun t => (u t).2) (Icc l b) ∧
    ∃ a : Amplitude d, (H d s 0).OnPath a ∧ ∀ y ∈ Icc l b, M.Spectral y (a y) (u y) := by
  have hv := hu.clamp hlb
  have hsub : Icc l b ⊆ forwardTime := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hl)
  have h₁ := (real_continuousOn (data_onPath_fst hv) (by linarith)).mono hsub
  have h₂ := (real_continuousOn (data_onPath_snd hv) (sub_nonneg.mpr hs)).mono hsub
  obtain ⟨a,ha,he⟩ := M.amplitude_exists hs hv
  refine ⟨h₁.congr ?_,h₂.congr ?_,a,ha,?_⟩
  · intro t ht
    simp only [clampTime_fixed ht]
  · intro t ht
    simp only [clampTime_fixed ht]
  · intro t ht
    simpa only [clampTime_fixed ht] using he t (hsub ht)

end FLRW
