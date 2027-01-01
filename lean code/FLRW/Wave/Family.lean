import FLRW.Wave.Continuity
import FLRW.Critical.Composition

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d} {q : M.ComparisonData P s b η U}
open CriticalEstimates

/-- One pair of actual trajectory families for every logarithmic weight. -/
structure WaveFamily (M : Model d) (P : SquarePartition d) (s b₁ : ℝ) where
  b : ℝ
  η : ℝ
  τ : ℝ
  K : ℝ
  ε : ℝ
  E : M.CriticalEstimates b₁ b τ
  sub : Suborder d s b₁
  F : CField d → Amplitude d
  S : CField d → CField d
  G : CField d → Amplitude d
  direct : E.Direct K ε F S
  reverse : E.Reverse K ε G
  U : LowConstants
  low : ∀ u ∈ input d b₁ ε, M.LowBounds b U (hNorm b₁ 0 u) (F u) (S u) ∧
      M.LowBounds b U (hNorm b₁ 0 u) (G u) u
  cmp : M.ComparisonData P s b η U
  graph : M.GraphData P s b η U.poly
  L : ℝ
  Lpos : 0 < L
  lip : ℝ
  lip_pos : 0 < lip
  constant : M.LipConstant lip
  gap : lip*L^M.k < M.ρ b 0/2
  unique : SameProfileUnique M b L

theorem wave_parameters (hp : M.p = M.pc) (hs : M.Regular s) (ha : M.Allowed s b₁)
    (P : SquarePartition d) : ∃ H : M.WaveFamily P s b₁, ∃ S γ ζ : ℝ,
      M.BandParameters s b₁ H.b S γ ζ H.η := by
  obtain ⟨b,S,γ,ζ,η,h⟩ := ha
  have hr := hs.lower h.sub.1
  let τ := M.ρ b₁ b / 20
  have ht : M.Rate b₁ b τ := by
    unfold Rate τ
    constructor <;> linarith [M.ρ_pos (hr.pos M) h.sub.2.2]
  obtain ⟨E⟩ := critical_estimates hr hp h.sub.2 ht
  obtain ⟨K,ε,F,φ,G,hf,hg⟩ := E.families
  obtain ⟨U,hl⟩ := both_bounds hf hg
  obtain ⟨q⟩ := h.comparison P U
  obtain ⟨g⟩ := h.graph P U.poly_pos
  obtain ⟨C,hc,hC,hU⟩ := M.backwardUnique hp
  have hc' : Continuous (fun x : ℝ => C*x^M.k) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr M.k_pos.le))
  have h0 := half_pos (M.ρ_pos E.bpos E.bpos)
  obtain ⟨L,hL,he⟩ := exists_small_pos hc'.continuousAt (c:=M.ρ b 0/2)
    (by rw [zero_rpow M.k_pos.ne',mul_zero];exact h0)
  exact ⟨⟨b,η,τ,K,ε,E,h.sub.1,F,φ,G,hf,hg,U,hl,q,g,L,hL,C,hc,hC,he,
    hU _ _ hL.le he⟩,S,γ,ζ,h⟩

theorem wave_family (hp : M.p = M.pc) (hs : M.Regular s) (ha : M.Allowed s b₁)
    (P : SquarePartition d) : Nonempty (M.WaveFamily P s b₁) :=
  ⟨(wave_parameters hp hs ha P).choose⟩

namespace WaveFamily
variable (H : M.WaveFamily P s b₁)

def inverse (u : CField d) := H.G u 0
def cut := min H.ε (min H.cmp.size (H.L / H.E.pairCost H.K))

lemma cut_pos : 0 < H.cut := lt_min H.direct.size.pos
  (lt_min H.cmp.size_pos (div_pos H.Lpos (H.E.pair_pos H.direct.size.one)))

lemma cut_input (hu : HBound b₁ 0 u H.cut) : u ∈ input d b₁ H.ε :=
  h_closed_iff.mpr (hu.mono (min_le_left _ _))

lemma cut_size (hu : HBound b₁ 0 u H.cut) : hNorm b₁ 0 u ≤ H.cmp.size :=
  hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))

lemma cut_L (hu : HBound b₁ 0 u H.cut) : H.E.pairCost H.K*hNorm b₁ 0 u ≤ H.L :=
  (le_div_iff₀' (H.E.pair_pos H.direct.size.one)).mp
    (hu.2.trans ((min_le_right _ _).trans (min_le_right _ _)))

end WaveFamily
end FLRW.Model
