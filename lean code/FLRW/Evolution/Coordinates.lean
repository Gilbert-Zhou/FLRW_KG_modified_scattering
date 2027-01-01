import FLRW.Evolution.Trajectory

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {s r : ℝ} {X : Type*} {l : Filter X}
  {U : X → CField d} {u : CField d} {I : Set ℝ} {a : Amplitude d}

lemma hTendsto_iff (hw : CoerciveWeight d s r) (hu : InH s r u)
    (hi : ∀ᶠ x in l, InH s r (U x)) : HTendsto s r U l u ↔
    Tendsto (fun x => hCoord hw (U x)) l (𝓝 (hCoord hw u)) := by
  have he : (fun x => hNorm s r (U x-u)) =ᶠ[l] fun x => ‖hCoord hw (U x)-hCoord hw u‖ := by
    filter_upwards [hi] with x hx
    rw [hCoord_eq hw hx,hCoord_eq hw hu,← coord_sub hx hu,norm_coord]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact ⟨fun h => h.tends.congr' he,fun h => ⟨hu,hi,h.congr' he.symm⟩⟩

lemma HTendsto.coord_limit (h : HTendsto s r U l u) (hw : CoerciveWeight d s r) :
    Tendsto (fun x => hCoord hw (U x)) l (𝓝 (hCoord hw u)) :=
  (hTendsto_iff hw h.atLimit h.near).mp h

theorem onTimeSet_iff_coords (hw : CoerciveWeight d s r) (hm : ∀ x ∈ I, InH s r (a x)) :
    (H d s r).OnTimeSet I a ↔ ContinuousOn (fun y => hCoord hw (a y)) I := by
  have hi (x : ℝ) : ∀ᶠ y in 𝓝[I] x, InH s r (a y) :=
    Eventually.mono self_mem_nhdsWithin hm
  exact ⟨fun h x hx => (hTendsto_iff hw (hm x hx) (hi x)).mp ⟨hm _ hx,hi x,h.2 _ hx⟩,
    fun h => ⟨hm,fun x hx => ((hTendsto_iff hw (hm x hx) (hi x)).mpr (h x hx)).tends⟩⟩

lemma Domain.OnTimeSet.congr {Y : Type*} {A : Domain Y} {f g : ℝ → Y}
    (ha : A.OnTimeSet I f) (he : EqOn g f I) : A.OnTimeSet I g := by
  refine ⟨fun t ht => by rw [he ht]; exact ha.1 _ ht,fun t ht => (ha.2 _ ht).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [he ht,he hy]

end FLRW
