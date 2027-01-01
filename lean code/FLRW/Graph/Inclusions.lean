import FLRW.Graph.Limits

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}
variable {f : ℕ → CField d}

theorem Allowed.from_H (ha : M.Allowed s b₁) (P : SquarePartition d)
    (hf : ∀ n, InH s (r+1) (f n)) (ht : HTendsto s (r+1) f atTop W) :
    M.TerminalLimit P s r b₁ f W := by
  obtain ⟨b,S,γ,ζ,η,h⟩ := ha
  have hl (n) := (hf n).lower h.sub.1.2 0
  have hu := ht.lower h.sub.1.2 0
  obtain ⟨A,⟨g⟩,hg⟩ := h.sample P hl hu
  have hp := h.eta
  exact TerminalLimit.of_tight (BandMajor.tight (fun n => g.forward (hg n) r)
    (by positivity) (ht.bandTight hf P)) h.sub.1.1 hl hu

theorem Allowed.to_H (ha : M.Allowed s b₁) (ht : M.TerminalLimit P s r b₁ f W) :
    HTendsto s (r-1) f atTop W := by
  obtain ⟨b,S,γ,ζ,η,h⟩ := ha
  obtain ⟨A,⟨g⟩,hg⟩ := h.sample P (fun n => (ht.seq n).1) ht.low
  have hp := h.eta
  have h0 : 0 < b₁ := (by positivity : (0:ℝ) ≤ d/2).trans_lt h.sub.1.1
  exact (BandMajor.tight (fun n => g.reverse (hg n) r)
    (by positivity) ht.tight).h_limit (ht.low.L2 h0)

theorem terminal_of_h (ha : M.Allowed s b₁) (P : SquarePartition d) (hW : InH s (r+1) W) :
    W ∈ (M.Terminal P s r b₁).carrier :=
  (ha.from_H P (f:=fun _ => W) (fun _ => hW)
    ⟨hW,.of_forall (fun _ => hW),by simp⟩).limit

theorem h_of_terminal (ha : M.Allowed s b₁) (hw : W ∈ (M.Terminal P s r b₁).carrier) :
    InH s (r-1) W :=
  (ha.to_H (TerminalLimit.const hw)).atLimit

theorem terminal_inclusions (ha : M.Allowed s b₁) (P : SquarePartition d) (r : ℝ) :
    (H d s (r+1)).Embeds (M.Terminal P s r b₁) ∧
      (M.Terminal P s r b₁).Embeds (H d s (r-1)) := by
  constructor
  · refine Domain.maps_of_seq (hMetric _ _ _) (Subset.refl _) (fun _ hx =>
      terminal_of_h ha P hx) ?_
    intro W hW f hf ht
    exact (ha.from_H P hf ⟨hW,.of_forall hf,ht⟩).tends
  refine Domain.maps_of_seq (M.terminal_metric P s r b₁) (Subset.refl _) (fun _ hx =>
    h_of_terminal ha hx) ?_
  intro W hW f hf ht
  exact (ha.to_H (P:=P) (r:=r) (f:=f) (W:=W) ⟨hW,hf,ht⟩).tends

end FLRW.Model
