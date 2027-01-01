import FLRW.Evolution.Continue
import FLRW.Evolution.WeakStability

noncomputable section
open Set Filter Topology Real
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r R x y : ℝ} {u : CField d} {a : Amplitude d}

theorem trajectory_of_restrictions
    (h : ∀ y ≥ (0:ℝ), M.Trajectory s r (Icc 0 y) a) :
    M.Trajectory s r forwardTime a := by
  refine ⟨(h 0 le_rfl).regular,Subset.rfl,ordConnected_Ici,⟨?_,?_⟩,?_⟩
  · exact fun y hy => (h y hy).mem (right_mem_Icc.mpr hy)
  · intro y hy
    have hy' : 0 ≤ y := hy
    have hi : Icc 0 (y+1) ∈ 𝓝[forwardTime] y := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show y < y+1 by linarith))] with x hx hx'
      exact ⟨hx,le_of_lt hx'⟩
    exact ((h (y+1) (by linarith)).path.2 y ⟨hy,by linarith⟩).mono_left
      (nhdsWithin_le_of_mem hi)
  · intro x y hx hy
    exact (h (max x y) (le_max_of_le_left hx)).eq
      ⟨hx,le_max_left _ _⟩ ⟨hy,le_max_right _ _⟩

theorem trajectory_of_compact (hβ : 1 ≤ M.β)
    (h : ∀ y ≥ (0:ℝ), ∃ a, M.Trajectory s r (Icc 0 y) a ∧ a 0 = u) :
    ∃ a, M.Trajectory s r forwardTime a ∧ a 0 = u := by
  choose! A ht hi using h
  let a : Amplitude d := fun y => A y y
  refine ⟨a,trajectory_of_restrictions ?_,hi 0 le_rfl⟩
  intro y hy
  refine (ht y hy).congr ?_
  intro x hx
  have h1 := (ht y hy).mono (Icc_subset_Icc_right hx.2) ordConnected_Icc
  exact (ht x hx.1).unique h1 hβ (left_mem_Icc.mpr hx.1)
    ((hi _ hx.1).trans (hi y hy).symm) (right_mem_Icc.mpr hx.1)

theorem global_trajectory (hs : M.Regular s) (hβ : 1 ≤ M.β) (hu : InH s r u)
    (h : ∀ y ≥ (0:ℝ), ∃ R, 0 ≤ R ∧
      ∀ x ∈ Icc (0:ℝ) y, ∀ a, M.Trajectory s r (Icc 0 x) a →
        a 0 = u → HBound s r (a x) R) :
    ∃ a, M.Trajectory s r forwardTime a ∧ a 0 = u := by
  apply trajectory_of_compact hβ
  intro y hy
  obtain ⟨R,hr,h'⟩ := h y hy
  exact continue_forward hs hβ hu hy hr h'

end FLRW.Model
