import FLRW.Weak.Equivalence
import FLRW.Linear.Limit
import FLRW.Linear.StrongContinuity
import FLRW.Linear.Iso
import FLRW.SobolevPath

/-! The exact Fourier operator is the graph defined by a genuine linear
weak solution with the selected terminal limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {s t : ℝ} {a : Amplitude d} {u : Path d} {w : CField d}

theorem field_continuousOn (ha : (H d s 0).OnPath a) (hs : 0 ≤ s) :
    ContinuousOn a forwardTime := by
  intro y hy
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (ha.2 y hy)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact norm_le_hNorm (InH.sub (ha.1 z hz) (ha.1 y hy)) hs

namespace Model
variable {M : Model d}

@[simp] theorem source_zero (M : Model d) (t : ℝ) : M.source t 0 = 0 := by
  have h : M.Spectral (max t 0) (M.source t 0) (0,0) := M.dataAmplitude_spec _ _
  exact h.unique_amp (M.spectral_zero (le_max_right t 0)) (le_max_right t 0)

theorem reduced_zero_iff (hs : 1/2 ≤ s) (hu : (DataSpace d s).OnPath u)
    (h : ∀ t ≥ (0:ℝ), M.Spectral t (a t) (u t)) :
    M.Reduced 0 u ↔ ∀ t ≥ (0:ℝ), a t = a 0 := by
  have h₁ := real_continuousOn (data_onPath_fst hu) (by linarith)
  have h₂ := real_continuousOn (data_onPath_snd hu) (by linarith)
  have hc := field_continuousOn (spectral_onPath_backward hs h hu) (by linarith)
  have hf : ForceSection (fun _ _ => 0) u (fun _ => 0) :=
    .of_forall fun _ => Lp.coeFn_zero ℝ 2 volume
  have hz : LocallyIntegrableOn (fun _ : ℝ => (0:RField d)) forwardTime volume :=
    continuousOn_const.locallyIntegrableOn measurableSet_Ici
  have hg : LocallyIntegrableOn (fun t => M.source t 0) forwardTime volume := by
    simp only [source_zero]
    exact continuousOn_const.locallyIntegrableOn measurableSet_Ici
  simp only [Reduced,zero_mul]
  rw [M.weak_iff_primitive h₁ h₂ (by exact measurable_const) hf hz h hc hg]
  constructor
  · intro hp y hy
    exact sub_eq_zero.mp (by simpa using (hp.eqn (show (0:ℝ) ≤ 0 from le_rfl) hy).symm)
  · intro he
    refine ⟨hc,fun _ _ hx hy => interval_forward hg hx hy,?_⟩
    intro x y hx hy
    simp [he x hx,he y hy]

theorem wave_linear (M : Model d) (hs : 1/2 ≤ s)
    (hw : InH (1/2) 0 w) (hw' : InH s 0 w) : M.Linear s (M.wave hw) := by
  have hu := M.wave_onPath hw hw'
  exact ⟨hu,(reduced_zero_iff hs hu (a := fun _ => w)
    (fun _ ht => M.wave_spec hw ht)).mpr (fun _ _ => rfl)⟩

theorem Linear.constant_spectral (hu : M.Linear s u) (hs : 1/2 ≤ s) :
    ∃ w : CField d, InH s 0 w ∧ ∀ t ≥ (0:ℝ), M.Spectral t w (u t) := by
  have hex : ∀ t : ℝ, ∃ w : CField d, M.Spectral (max t 0) w (u (max t 0)) := by
    intro t
    have hi : InData s (u (max t 0)) := hu.1.1 _ (le_max_right _ _)
    exact ⟨_,M.dataAmplitude_spec (le_max_right _ _) (hi.weaken hs)⟩
  choose a ha using hex
  have h : ∀ t ≥ (0:ℝ), M.Spectral t (a t) (u t) :=
    fun y hy => by simpa only [max_eq_left hy] using ha y
  have hconst := (reduced_zero_iff hs hu.1 h).mp hu.2
  refine ⟨a 0,((h 0 le_rfl).iff_data le_rfl).mp (hu.1.1 0 le_rfl),?_⟩
  intro y hy
  rw [← hconst y hy]
  exact h y hy

theorem linearAt_iff {D : Data d} (ht : 0 ≤ t) :
    M.LinearAt t w D ↔ InH (1/2) 0 w ∧ M.Spectral t w D := by
  constructor
  · rintro ⟨U,hU,rfl,hlim⟩
    obtain ⟨z,hz,he⟩ := hU.constant_spectral le_rfl
    have hwz := tendsto_nhds_unique hlim (M.spectral_limit hz he)
    rw [hwz]
    exact ⟨hz,he t ht⟩
  · rintro ⟨hw,h⟩
    exact ⟨M.wave hw,M.wave_linear le_rfl hw hw,(M.wave_spec hw ht).unique_data h,
      M.wave_limit hw⟩

theorem LinearAt.unique_data {D E : Data d} (h : M.LinearAt t w D) (h' : M.LinearAt t w E)
    (ht : 0 ≤ t) : D = E :=
  ((linearAt_iff ht).mp h).2.unique_data ((linearAt_iff ht).mp h').2

theorem LinearAt.unique_amp {D : Data d} {z : CField d} (h : M.LinearAt t w D)
    (h' : M.LinearAt t z D) (ht : 0 ≤ t) : w = z :=
  ((linearAt_iff ht).mp h).2.unique_amp ((linearAt_iff ht).mp h').2 ht

end Model
end FLRW
