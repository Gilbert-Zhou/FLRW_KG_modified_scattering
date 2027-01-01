import FLRW.Weak.WeightedVariation
import FLRW.WeakConjugate
import FLRW.Velocity

/-! Coordinate calculus for changes of time and of the dependent variable. -/
noncomputable section
open Real Filter Topology Set MeasureTheory
namespace FLRW

variable {d : ℕ} {s b r q : ℝ} {a g : Amplitude d} {u : Path d}

@[simp] theorem time_zero : time 0 = 0 := by simp [time]
@[simp] theorem ell_zero : ell 0 = 0 := by simp [ell]

theorem time_cont : Continuous time := continuous_iff_continuousAt.mpr
  fun y => (hasDerivAt_time y).continuousAt

theorem ell_cont : ContinuousOn ell forwardTime :=
  fun _ ht => (hasDerivAt_ell ht).continuousAt.continuousWithinAt

theorem Domain.OnPath.reparam {X : Type*} {A : Domain X} {f : ℝ → X} {φ : ℝ → ℝ}
    (ha : A.OnPath f) (h : ContinuousOn φ forwardTime) (hφ : MapsTo φ forwardTime forwardTime) :
    A.OnPath (fun t => f (φ t)) :=
  ⟨fun t ht => ha.1 _ (hφ ht), fun t ht => (ha.2 _ (hφ ht)).comp
    ((h t ht).tendsto_nhdsWithin hφ)⟩

theorem Domain.OnPath.congr {X : Type*} {A : Domain X} {f g : ℝ → X}
    (ha : A.OnPath f) (h : EqOn g f forwardTime) : A.OnPath g := by
  refine ⟨fun t ht => by rw [h ht]; exact ha.1 _ ht,fun t ht => (ha.2 _ ht).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [h ht,h hy]

theorem onPath_of_coords {A : Amplitude d} (hm : ∀ y ≥ (0:ℝ), InH s r (a y))
    (hA : ContinuousOn A forwardTime) (he : ∀ y hy, A y = coord (hm y hy)) :
    (H d s r).OnPath a := by
  refine ⟨hm,?_⟩
  intro t ht
  refine (tendsto_iff_dist_tendsto_zero.mp (hA t ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change dist (A y) (A t) = hNorm s r (a y-a t)
  rw [hNorm_sub_eq_dist (hm y hy) (hm t ht), he y hy, he t ht]

theorem onPath_weaken (ha : (H d s r).OnPath a) (hb : b ≤ s) (hq : q ≤ r) :
    (H d b q).OnPath a := by
  refine ⟨fun t ht => InH.mono (ha.1 t ht) hb hq,?_⟩
  intro t ht
  refine squeeze_zero' (Eventually.of_forall fun _ => hNorm_nonneg _ _ _) ?_ (ha.2 t ht)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((InH.sub (ha.1 y hy) (ha.1 t ht)).weaken hb hq).2

theorem onPath_smul (ha : (H d s r).OnPath a) {c : ℝ → ℝ} (hc : ContinuousOn c forwardTime) :
    (H d s r).OnPath (fun t => c t • a t) := by
  obtain ⟨A,hA,h⟩ := onPath_coords ha
  refine onPath_of_coords (fun t ht => InH.real_smul (ha.1 _ ht) _) (hc.smul hA.continuousOn) ?_
  intro t ht
  exact by rw [coord_real_smul (ha.1 t ht), ← h t ht]; rfl

theorem onPath_add (ha : (H d s r).OnPath a) (hg : (H d s r).OnPath g) :
    (H d s r).OnPath (fun t => a t + g t) := by
  obtain ⟨A,hA,h⟩ := onPath_coords ha
  obtain ⟨G,hG,h'⟩ := onPath_coords hg
  refine onPath_of_coords (fun t ht => InH.add (ha.1 _ ht) (hg.1 _ ht))
    (hA.continuousOn.add hG.continuousOn) ?_
  intro t ht
  rw [coord_add (ha.1 t ht) (hg.1 t ht),← h t ht,← h' t ht]
  rfl

theorem data_onPath_mk (h₁ : (H d (s+1/2) 0).OnPath (fun t => complexify (u t).1))
    (h₂ : (H d (s-1/2) 0).OnPath (fun t => complexify (u t).2)) : (DataSpace d s).OnPath u := by
  refine ⟨fun t ht => show InData s _ from ⟨h₁.1 _ ht,h₂.1 _ ht⟩,?_⟩
  intro t ht
  have h := (h₁.2 _ ht).add (h₂.2 _ ht)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards with y
  simp only [DataSpace,H,dataNorm, Prod.fst_sub, Prod.snd_sub,map_sub]

theorem onPath_scaled (hu : (DataSpace d s).OnPath u) (a : ℝ) :
    (DataSpace d s).OnPath (fun t => scalePair a t (u t)) := by
  have hA : ContinuousOn (fun t => T t ^ a) forwardTime :=
    fun _ ht => (hasDerivAt_weight a ht).continuousAt.continuousWithinAt
  have hB : ContinuousOn (fun t => a / T t) forwardTime :=
    fun t ht => ((hasDerivAt_const t a).div (hasDerivAt_T t)
      (T_pos ht).ne').continuousAt.continuousWithinAt
  have hx := data_onPath_fst hu
  have hg := onPath_add (data_onPath_snd hu)
    (onPath_smul (onPath_weaken hx (by linarith : s-1/2 ≤ s+1/2) le_rfl) hB)
  apply data_onPath_mk
  · simpa only [scalePair,map_smul] using onPath_smul hx hA
  · simpa only [scalePair,map_smul,map_add] using onPath_smul hg hA

theorem Model.v_onPath_iff (M : Model d) (s : ℝ) (u : Path d) :
    (DataSpace d s).OnPath (M.v u) ↔ (DataSpace d s).OnPath u :=
  ⟨fun h => (onPath_scaled h (-M.h)).congr (M.unscale_v u).symm, fun h => onPath_scaled h M.h⟩

end FLRW
