import FLRW.Graph.Inclusions
import FLRW.Graph.Transport

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}
variable {f : ℕ → CField d}

theorem TerminalLimit.change (ht : M.TerminalLimit P s r b₁ f W)
    (ha : M.Allowed s b₁) (Q : SquarePartition d) (hc : M.Allowed s c) :
    M.TerminalLimit Q s r c f W := by
  have hs := ha.to_H ht
  have hu (n) := (h_of_terminal ha (ht.seq n)).lower hc.suborder.2 0
  obtain ⟨b,S,γ,ζ,η,h⟩ := ha
  obtain ⟨A,⟨g⟩,hg⟩ := h.sample P (fun n => (ht.seq n).1) ht.low
  exact TerminalLimit.of_tight (g.change_partition Q hg ht.tight) hc.suborder.1
    hu (hs.lower hc.suborder.2 0)

theorem terminal_embed (ha : M.Allowed s b₁) (hc : M.Allowed s c)
    (P Q : SquarePartition d) (r : ℝ) :
    (M.Terminal P s r b₁).Embeds (M.Terminal Q s r c) := by
  refine Domain.maps_of_seq (M.terminal_metric P s r b₁) (Subset.refl _)
    (fun _ hx => ((TerminalLimit.const hx).change ha Q hc).limit) ?_
  intro W hw f hf ht
  have hl : M.TerminalLimit P s r b₁ f W := ⟨hw,hf,ht⟩
  exact (hl.change ha Q hc).tends

theorem terminal_independent (ha : M.Allowed s b₁) (hc : M.Allowed s c)
    (P Q : SquarePartition d) (r : ℝ) :
    (M.Terminal P s r b₁).SameTopology (M.Terminal Q s r c) := by
  have h1 := terminal_embed ha hc P Q r
  have h2 := terminal_embed hc ha Q P r
  exact ⟨Subset.antisymm (fun _ hx => h1.2.1 hx) (fun _ hx => h2.2.1 hx),h1,h2⟩

end FLRW.Model
