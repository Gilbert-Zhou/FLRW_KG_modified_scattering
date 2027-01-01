import FLRW.Wave.Domains

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d} {q : M.ComparisonData P s b η U}
open CriticalEstimates
namespace WaveFamily
variable (H : M.WaveFamily P s b₁)
variable {f : ℕ → CField d}

lemma direct_cont (hu : HBound b₁ 0 u H.cut) (hf : ∀ n, HBound b₁ 0 (f n) H.cut)
    (ht : HTendsto b₁ 0 f atTop u) : HTendsto H.b 0 (fun n => H.S (f n)) atTop (H.S u) :=
  ⟨(H.direct.output (H.cut_input hu)).1,
    .of_forall (fun n => (H.direct.output (H.cut_input (hf n))).1),
    H.direct.maps.tends (f:=f) (hMetric _ _ _) (H.cut_input hu)
      (.of_forall fun n => H.cut_input (hf n)) ht.tends⟩

lemma reverse_cont (hu : HBound b₁ 0 u H.cut) (hf : ∀ n, HBound b₁ 0 (f n) H.cut)
    (ht : HTendsto b₁ 0 f atTop u) :
    HTendsto H.b 0 (fun n => H.G (f n) 0) atTop (H.G u 0) :=
  ⟨(H.reverse.output (H.cut_input hu)).1,
    .of_forall (fun n => (H.reverse.output (H.cut_input (hf n))).1),
    H.reverse.maps.tends (f:=f) (hMetric _ _ _) (H.cut_input hu)
      (.of_forall fun n => H.cut_input (hf n)) ht.tends⟩

lemma terminal_limit (hu : u ∈ H.front r) (hf : ∀ n, f n ∈ H.front r)
    (ht : HTendsto s r f atTop u) :
    M.TerminalLimit P s r b₁ (fun n => H.S (f n)) (H.S u) :=
  H.cmp.forward_seq H.graph H.sub (fun n => H.direct_low (hf n).2)
    (fun n => H.cut_size (hf n).2) (fun n => H.trace (hf n).2)
    (fun n => (hf n).1) ht
    (H.direct_cont hu.2 (fun n => (hf n).2) (ht.lower H.sub.2 0))

lemma initial_limit (hu : u ∈ H.back r) (hf : ∀ n, f n ∈ H.back r)
    (ht : M.TerminalLimit P s r b₁ f u) :
    HTendsto s r (fun n => H.inverse (f n)) atTop (H.inverse u) :=
  H.cmp.backward_seq H.graph.eta H.E.bpos (fun n => H.reverse_low (hf n).2)
    (fun n => H.cut_size (hf n).2) ht (H.reverse_cont hu.2 (fun n => (hf n).2) ht.low)

theorem front_maps (r : ℝ) :
    (FLRW.H d s r).Maps (M.Terminal P s r b₁) H.S (H.front r) := by
  obtain ⟨N⟩ := norm_data P r H.sub.2
  refine Domain.maps_of_seq (hMetric _ _ _) (fun _ hx => hx.1)
    (fun _ hx => (H.front_norm N hx).1) ?_
  intro u hu f hf ht
  exact (H.terminal_limit hu hf ⟨hu.1,.of_forall (fun n => (hf n).1),ht⟩).tends

theorem back_maps (r : ℝ) :
    (M.Terminal P s r b₁).Maps (FLRW.H d s r) H.inverse (H.back r) := by
  obtain ⟨N⟩ := norm_data P r H.sub.2
  refine Domain.maps_of_seq (M.terminal_metric P s r b₁) (fun _ hx => hx.1)
    (fun _ hx => (H.back_norm N hx).1) ?_
  intro u hu f hf ht
  exact (H.initial_limit hu hf ⟨hu.1,fun n => (hf n).1,ht⟩).tends

end WaveFamily
end FLRW.Model
