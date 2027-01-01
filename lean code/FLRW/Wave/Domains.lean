import FLRW.Wave.Paired

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d} {q : M.ComparisonData P s b η U}
open CriticalEstimates
namespace WaveFamily
variable (H : M.WaveFamily P s b₁)

def front (r : ℝ) := {u : CField d | InH s r u ∧ HBound b₁ 0 u H.cut}
def back (r : ℝ) := {W : CField d | W ∈ (M.Terminal P s r b₁).carrier ∧ HBound b₁ 0 W H.cut}

lemma front_ball (N : NormData P s r b₁) :
    (FLRW.H d s r).ClosedBallAt 0 (H.cut/N.low) ⊆ H.front r := by
  intro u hu
  have hh := h_closed_iff.mp hu
  exact ⟨hh.1,(N.from_top hh.1).mono ((le_div_iff₀' N.low_pos).mp hh.2)⟩

lemma front_neighborhood (r : ℝ) : (FLRW.H d s r).Neighborhood 0 (H.front r) := by
  obtain ⟨N⟩ := norm_data P r H.sub.2
  exact ⟨⟨inH_zero _ _,H.zero_mem⟩,fun _ hx => hx.1,
    H.cut/N.low,div_pos H.cut_pos N.low_pos,fun _ hx => H.front_ball N ⟨hx.1,hx.2.le⟩⟩

lemma back_neighborhood (r : ℝ) : (M.Terminal P s r b₁).Neighborhood 0 (H.back r) := by
  refine ⟨⟨M.terminal_zero P s r b₁,H.zero_mem⟩,fun _ hx => hx.1,H.cut,H.cut_pos,?_⟩
  intro W hw
  have hh := (M.terminal_low P s r b₁ W 0).trans hw.2.le
  rw [sub_zero] at hh
  exact ⟨hw.1,hw.1.1,hh⟩

lemma front_norm (N : NormData P s r b₁) (hu : u ∈ H.front r) :
    H.S u ∈ (M.Terminal P s r b₁).carrier ∧
    (M.Terminal P s r b₁).dist (H.S u) 0 ≤ H.cmp.fwdScale N*hNorm s r u := by
  have hi : InH s r (H.F u 0) := by rw [H.trace hu.2];exact hu.1
  have hh := H.cmp.forward_norm N H.graph (H.direct_low hu.2) (H.cut_size hu.2) hi
    (by rw [H.trace hu.2];exact (N.from_top hu.1).2)
  rwa [H.trace hu.2] at hh

lemma back_norm (N : NormData P s r b₁) (hw : W ∈ H.back r) :
    HBound s r (H.inverse W) (H.cmp.bwdScale N*(M.Terminal P s r b₁).dist W 0) :=
  H.cmp.backward_norm N (H.reverse_low hw.2) (H.cut_size hw.2) H.graph.eta
    H.E.bpos.le hw.1 (by simpa only [sub_zero] using M.terminal_low P s r b₁ W 0)

end WaveFamily
end FLRW.Model
