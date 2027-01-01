import FLRW.Graph.Sequence
import FLRW.Graph.Comparison

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}
variable {f : ℕ → CField d}

structure TerminalLimit (M : Model d) (P : SquarePartition d) (s r b₁ : ℝ)
    (f : ℕ → CField d) (W : CField d) : Prop where
  limit : W ∈ (M.Terminal P s r b₁).carrier
  seq : ∀ n, f n ∈ (M.Terminal P s r b₁).carrier
  tends : Tendsto (fun n => (M.Terminal P s r b₁).dist (f n) W) atTop (𝓝 0)

namespace TerminalLimit

lemma low (h : M.TerminalLimit P s r b₁ f W) : HTendsto b₁ 0 f atTop W :=
  ⟨h.limit.1,.of_forall (fun n => (h.seq n).1),squeeze_zero (fun n => hNorm_nonneg _ _ _)
    (fun n => M.terminal_low P s r b₁ (f n) W) h.tends⟩

lemma tight (h : M.TerminalLimit P s r b₁ f W) :
    BandTight s r (fun n => M.B P (f n)) :=
  BandTight.of_limit (fun n => (h.seq n).2) h.limit.2
    (squeeze_zero (fun n => bandNorm_nonneg _ _ _)
      (fun n => M.terminal_high P s r b₁ (f n) W) h.tends)

lemma of_tight (h : BandTight s r (fun n => M.B P (f n)))
    (hb : (d:ℝ)/2 < b₁) (hx : ∀ n, InH b₁ 0 (f n)) (ht : HTendsto b₁ 0 f atTop W) :
    M.TerminalLimit P s r b₁ f W := by
  obtain ⟨hw,hl⟩ := h.limit (fun j _ => M.B_limit P ht hb j)
  exact ⟨⟨ht.atLimit,hw⟩,fun n => ⟨hx n,h.finite n⟩,
    by simpa only [Terminal,zero_add] using ht.tends.add hl⟩

lemma const (hw : W ∈ (M.Terminal P s r b₁).carrier) :
    M.TerminalLimit P s r b₁ (fun _ => W) W :=
  ⟨hw,fun _ => hw,by simp [Terminal]⟩

end TerminalLimit

lemma BandParameters.sub (h : M.BandParameters s b₁ b S γ ζ η) :
    Suborder d s b₁ ∧ Suborder d b₁ b := by
  obtain ⟨_,_,hb,hb',hs,_⟩ := h
  exact ⟨⟨hb.trans hb',hs⟩,hb,hb'⟩

lemma BandParameters.sample (h : M.BandParameters s b₁ b S γ ζ η)
    (P : SquarePartition d) (hf : ∀ n, InH b₁ 0 (f n)) (ht : HTendsto b₁ 0 f atTop W) :
    ∃ A : ℝ, Nonempty (M.GraphData P s b η A) ∧ ∀ n, HBound b 0 (f n) A := by
  have h' := h.sub.2.2
  obtain ⟨A,hA,hh⟩ := (ht.lower h' 0).uniform (fun n => (hf n).lower h' _)
  exact ⟨A,h.graph P hA,hh⟩

end FLRW.Model
