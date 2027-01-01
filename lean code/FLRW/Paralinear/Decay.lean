import FLRW.Paralinear.Rates

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

open Paralinear
def BandDecay (P : SquarePartition d) (b S θ e A : ℝ) : Prop :=
  ∀ {j : ℕ}, 1 ≤ j →
    ∀ {F : ℂ → ℂ} {D : ℂ → Der} {C H L Z : ℝ} {u f : CField d},
    DiscJet F D θ L C H → Dyadic.HighBound d F S L C →
    HBound b 0 u Z → embeddingConst d b * Z ≤ L → Acts F u f →
    ‖P.project j f - df D u (P.project j u)‖ ≤ A * (C+H*Z^θ) * Z * freq j^(-e)

namespace Model.BandParameters
variable {M : Model d} {s b₁ S ζ η : ℝ}

theorem decay (h : M.BandParameters s b₁ b S γ ζ η) (P : SquarePartition d) :
    ∃ A, 0 < A ∧ BandDecay P b S M.θ (s+4*η) A := by
  obtain ⟨hs,_,hd,hb,hb',hg,hg',hz,hz',_,_,h1,h2⟩ := h
  let τ := γ/M.θ
  have hp := M.θ_pos
  have he : τ*M.θ = γ := div_mul_cancel₀ _ hp.ne'
  have ht : 0 < τ := div_pos hg hp
  have ht' : τ < min 1 (b - (d:ℝ)/2) := (div_lt_iff₀' hp).mpr hg'
  have hb0 : (d:ℝ)/2 < b - τ := by linarith [(lt_min_iff.mp ht').2]
  obtain ⟨A,ha,hA⟩ := P.split_estimate hb0 ht (lt_min_iff.mp ht').1.le hp
    (hb.trans (hb'.trans hs)).le
  let X := embeddingConst d (b-τ)
  have hx : 0 ≤ X := embeddingConst_nonneg _ _
  refine ⟨c₁ S b + c₂ X M.θ A + c₃ X M.θ,by unfold c₁ c₂ c₃; positivity,?_⟩
  intro j hj F D C H L Z u f hf htame hu hL hact
  have hn := freq_one j
  have hr := one_le_rpow hn (sub_nonneg.mpr hz'.le)
  obtain ⟨h3,h4,h5⟩ := three_powers (τ := τ) (θ := M.θ) hn hz.le (mul_pos ht hp).le
    h1.le (by rw [he]; exact h2.le)
  exact (hA j hj _ hr hf htame hu hL hact).trans
    (combine (freq_pos _) (zero_lt_one.trans_le hr) ha.le hx hu.nonneg hf.nonneg hf.cost h3 h4 h5)

end Model.BandParameters
end FLRW
