import FLRW.Evolution.WeakStability
import FLRW.Evolution.Deriv

/-! Back to the prescribed solution class, with no a priori bound on the
competing physical solution except for the regularity in Solves. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s : ℝ} {u v : Path d} {a b : Amplitude d}
  {D : Data d}

theorem force_path (hs : M.Regular s) (hu : (DataSpace d s).OnPath u) :
    M.ForceOf u (M.actualForce u) ∧
    (H d (s-1/2) 0).OnPath (fun y => complexify (M.actualForce u y)) := by
  have h := onPath_weaken (data_onPath_fst ((M.v_onPath_iff s u).mpr hu))
    (by linarith : s ≤ s+1/2) le_rfl
  have hv := h.reparam time_cont.continuousOn (fun _ hy => time_nonneg hy)
  have hh (y : ℝ) (hy : 0 ≤ y) : HTendsto s 0 (fun t => complexify (M.actualForce u t))
      (𝓝[forwardTime] y) (complexify (M.actualForce u y)) :=
    M.power_limit hs (U := fun t => (M.v u (time t)).1) (u := (M.v u (time y)).1)
      ⟨hv.1 y hy,Eventually.mono self_mem_nhdsWithin hv.1,hv.2 _ hy⟩
  refine ⟨actualForce_spec (fun t ht => ?_),onPath_weaken
    (show (H d s 0).OnPath (fun y => complexify (M.actualForce u y)) from
    ⟨fun y hy => (hh y hy).atLimit,fun y hy => (hh y hy).tends⟩)
      (by linarith : s-1/2 ≤ s) le_rfl⟩
  exact ((InH.bounded (h.1 t ht) hs.1).1.of_complexify).1

theorem Solves.trajectory (hu : M.Solves s u) (hs : M.Regular s) (he : M.AmplitudeOf u a) :
    M.Trajectory s 0 forwardTime a := by
  have ha := (he.paths (hs.half M).le).mp hu.1
  obtain ⟨hf,hc⟩ := force_path hs hu.1
  have hI := ((solves_iff_amplitudeEquation (hs.half M).le he hf hc).mp hu).flow hf
  have h := (primitive_iff_origin (field_continuousOn ha (hs.pos M).le)
    (M.slope_cont (real_continuousOn hc (sub_nonneg.mpr (hs.half M).le)))).mpr hI
  refine ⟨hs,Subset.rfl,ordConnected_Ici,ha,?_⟩
  intro x y hx hy
  have hE : EqOn (fun t => M.rhs t (a t)) (M.slope (M.actualForce u)) forwardTime :=
    fun _ ht => amplitude_rhs he ht
  rw [intervalIntegral.integral_congr (hE.mono (ordConnected_Ici.uIcc_subset hx hy)),h.eqn hx hy]

theorem Trajectory.recover (ha : M.Trajectory s 0 forwardTime a) :
    M.Orbit s (M.recoverPath a) a ∧
      M.SolvesFrom s (M.initialData (a 0)) (M.recoverPath a) := by
  have hs := (ha.regular.half M).le
  have he := M.recoverPath_amplitude hs ha.path
  obtain ⟨hf,hc⟩ := force_path ha.regular ((he.paths hs).mpr ha.path)
  have hI : M.FlowIntegral a (M.actualForce (M.recoverPath a)) := by
    intro y hy
    have hE : EqOn (fun t => M.rhs t (a t)) (M.slope (M.actualForce (M.recoverPath a)))
        forwardTime := fun _ ht => amplitude_rhs he ht
    rw [← intervalIntegral.integral_congr (hE.mono
      (ordConnected_Ici.uIcc_subset (show (0:ℝ) ≤ 0 from le_rfl) hy)),ha.eq (show (0:ℝ) ≤ 0 from le_rfl) hy]
  have h := hI.recover hs ha.path hf hc
  exact ⟨h.1,h.2.1⟩

theorem SolvesFrom.global (hu : M.SolvesFrom s D u) (hs : M.Regular s) (hβ : 1 ≤ M.β) :
    M.GlobalFrom s D u := by
  refine ⟨hu,hu.1.cauchyClass (hs.half M).le,?_⟩
  intro v hv
  obtain ⟨a,_,he⟩ := M.amplitudeOf_exists (hs.half M).le hu.1.1
  obtain ⟨b,_,he'⟩ := M.amplitudeOf_exists (hs.half M).le hv.1.1
  refine he'.unique_path he ((hv.1.trajectory hs he').unique (hu.1.trajectory hs he) hβ
    (show (0:ℝ) ≤ 0 from le_rfl) ?_)
  rw [he.trace.1,he'.trace.1,hu.2,hv.2]

end FLRW.Model
