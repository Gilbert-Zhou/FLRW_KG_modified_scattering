import FLRW.Evolution.Join
import FLRW.Evolution.Local

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r R : ℝ}

/-- The same time increment works for restarts to either side, uniformly in
the location of the interval. Only the traces at the endpoints are used. -/
theorem extension (M : Model d) (hs : M.Regular s) (hb : 1 ≤ M.β)
    (r : ℝ) (hr : 0 ≤ R) : ∃ τ : ℝ, 0 < τ ∧ ∀ l b, 0 ≤ l → l ≤ b →
    ∀ a : Amplitude d, M.Trajectory s r (Icc l b) a →
    (HBound s r (a b) R → ∃ v, M.Trajectory s r (Icc l (b+τ)) v ∧ EqOn v a (Icc l b) ∧
      ∀ y ∈ Icc b (b+τ), HBound s r (v y) (2*R)) ∧
    (HBound s r (a l) R → ∃ v, M.Trajectory s r (Icc (max 0 (l-τ)) b) v ∧ EqOn v a (Icc l b) ∧
      ∀ y ∈ Icc (max 0 (l-τ)) l, HBound s r (v y) (2*R)) := by
  obtain ⟨τ,hτ,h⟩ := M.local_solution hs hb r hr
  refine ⟨τ,hτ,?_⟩
  intro l b hl hlb a ha
  constructor
  · intro hx
    have ht := le_add_of_nonneg_right (a := b) hτ.le
    obtain ⟨w,hw,he,hr'⟩ := h b (b+τ) b (hl.trans hlb) ⟨le_rfl,ht⟩ (by linarith) _ hx
    obtain ⟨v,hv,he₁,he₂⟩ := ha.join hw hlb ht he.symm
    exact ⟨v,hv,he₁,fun y hy => by rw [he₂ hy]; exact hr' y hy⟩
  · intro hx
    have ht := max_le hl (sub_le_self l hτ.le)
    obtain ⟨w,hw,he,hr'⟩ := h (max 0 (l-τ)) l l (le_max_left _ _) ⟨ht,le_rfl⟩
      (by linarith [le_max_right (0:ℝ) (l-τ)]) _ hx
    obtain ⟨v,hv,he₁,he₂⟩ := hw.join ha ht hlb he
    exact ⟨v,hv,he₂,fun y hy => by rw [he₁ hy]; exact hr' y hy⟩

end FLRW.Model
