import FLRW.Flow.PairConsequences

/-! Nonzero data cannot have the zero profile. The small radius is
constructed here, not imposed on the scattering statement. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW

theorem exists_small_pos {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f 0) (hc : f 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ f ε < c := by
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and (hf.continuousWithinAt.eventually (gt_mem_nhds hc))).exists

namespace Model
variable {d : ℕ} {M : Model d} {s b η C δ : ℝ}

theorem backward_radius (hp : M.p = M.pc) (hb : Suborder d s b) (hr : M.Rate s b η) :
    ∃ L : ℝ, 0 < L ∧ ∀ W : CField d, ∀ u v : Path d, ∀ a b : Amplitude d,
      M.BackwardClass (M.ρ s 0/2) L W u a → M.BackwardClass (M.ρ s 0/2) L W v b →
      EqOn a b forwardTime ∧ EqOn u v forwardTime := by
  obtain ⟨A,_,_,h⟩ := M.backwardUnique hp
  have hc : Continuous (fun x : ℝ => A * x ^ M.k) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr M.k_pos.le))
  obtain ⟨L,hL,he⟩ := exists_small_pos hc.continuousAt
    (c := M.ρ s 0/2) (by rw [zero_rpow M.k_pos.ne',mul_zero]; exact (hr.half hb).1)
  exact ⟨L,hL,h _ _ hL.le he⟩

theorem exclusion_radius (hp : M.p = M.pc) (hb : Suborder d s b) (hr : M.Rate s b η)
    (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ ∈ Icc (0:ℝ) ε, ∀ u : Path d, ∀ a : Amplitude d, ∀ W : CField d,
      M.Orbit s u a → M.PairBounds s b η C δ u a W → u 0 ≠ 0 → W ≠ 0 := by
  obtain ⟨L,hL,he⟩ := backward_radius hp hb hr
  obtain ⟨ε,hε,hε'⟩ := exists_small_pos (f := fun x => |C| * x) (c := L)
    (by fun_prop) (by simpa only [mul_zero] using hL)
  refine ⟨ε,hε,?_⟩
  intro δ hδ u a W ho h hne hW
  subst W
  have hδ' : C*δ ≤ L := (mul_le_mul (le_abs_self _) hδ.2 hδ.1 (abs_nonneg _)).trans hε'.le
  have h1 := h.backwardClass hb (hr.half hb).2 (by linarith [M.d_ge,hb.1,hb.2]) ho hδ'
  have h2 := M.backward_zero (M.ρ s 0/2) hL.le
  exact hne ((he _ _ _ _ _ h1 h2).2 (mem_Ici.mpr (le_refl (0:ℝ))))

theorem critical_nonzero (hp : M.p = M.pc) (hb : Suborder d s b) (hr : M.Rate s b η) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ ∈ Icc (0:ℝ) ε, ∀ u : Path d, ∀ a : Amplitude d, ∀ W : CField d,
      M.Orbit s u a → M.PairBounds s b η C δ u a W →
      ∀ D E : ℝ, M.PhysicalBounds s b η D E u W → u 0 ≠ 0 →
        ¬ M.Ordinary u ∧ M.PeakLimit u W := by
  obtain ⟨ε,hε,h⟩ := exclusion_radius hp hb hr C
  refine ⟨ε,hε,?_⟩
  intro δ hδ u a W ho ha D E he hn
  have hW := h δ hδ u a W ho ha hn
  exact ⟨(he.zprofile hb hr).not_ordinary hW,he.peak hb hr hW⟩

end Model
end FLRW
