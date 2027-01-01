import FLRW.Paralinear.Split
import FLRW.Critical.Peaks

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

open Smoothing

theorem HBound.ball (hu : HBound b 0 u H) (hb : (d:ℝ)/2 < b)
    (hL : embeddingConst d b * H ≤ L) : u ∈ Smoothing.ball d L :=
  (hu.sup hb).1.in_ball ((hu.sup hb).2.trans hL)

namespace SquarePartition
variable (P : SquarePartition d) {S : ℝ}

theorem split_estimate (hb : (d:ℝ)/2 < b-τ) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hθ : 0 < θ) (hS : b ≤ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ (j : ℕ), 1 ≤ j → ∀ (R : ℝ), 1 ≤ R →
    ∀ {F : ℂ → ℂ} {D : ℂ → Der} {C H L Z : ℝ} {u f : CField d},
    DiscJet F D θ L C H → Dyadic.HighBound d F S L C →
    HBound b 0 u Z → embeddingConst d b * Z ≤ L → Acts F u f →
    ‖P.project j f - df D u (P.project j u)‖ ≤
      2 * (2^S * freq j^(-S) * C * (2^(S-b) * R^(S-b) * Z)) +
      A * freq j^(-(τ*θ)) * (H * (2*embeddingConst d (b-τ)*Z)^θ) * (R^(-b) * Z) +
      2*(H*(embeddingConst d (b-τ)*(R^(-τ)*Z))^θ*(R^(-b)*Z)) := by
  obtain ⟨A,ha,hA⟩ := P.comm_matrix (mul_pos ht hθ).le
  refine ⟨A,ha,?_⟩
  intro j hj R hr F D C H L Z u f h htame hz hL hf
  let v := lowPass R u
  have hd : 0 ≤ (d:ℝ) / 2 := by positivity
  have hb' : (d:ℝ)/2 < b := by linarith
  have hS' := hd.trans (hb'.le.trans hS)
  have hu := hz.ball hb' hL
  have hv : v ∈ ball d L := (hz.lowPass R).ball hb' hL
  have hw : HBound S 0 v (2^(S-b) * R^(S-b) * Z) := hz.raiseLow hS hr
  have hp := zero_lt_one.trans_le hr
  have hZ := hz.nonneg
  have he := embeddingConst_nonneg d (b-τ)
  have hn := (hz.cutHigh ht.le hp).ball hb le_rfl
  have hU := (hz.1.highPass (hd.trans hb'.le) hp).trans
    (mul_le_mul_of_nonneg_left hz.2 (by positivity))
  obtain ⟨g,hg,hg'⟩ := htame v hw.1 hv
  have hc := h.nonneg
  have hH := h.cost
  have hcomm := hA (h.matrix hv) (H := H * (2*embeddingConst d (b-τ)*Z)^θ) (by positivity)
    (h.spatial hb ht ht' hv (hz.lowPass R)) j (u-v)
  have hcomm' := hcomm.trans (mul_le_mul_of_nonneg_left hU (by have := freq_pos j; positivity))
  refine (h.split_bound P j hu hv hn hf hg hcomm' (by positivity) hU).trans ?_
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  have hf' := P.project_decay hj hS' (hg'.mono (mul_le_mul_of_nonneg_left hw.2 hc))
  have hv' := P.project_decay hj hS' hw
  exact (add_le_add hf' (mul_le_mul_of_nonneg_left hv' hc)).trans_eq (by ring)

end SquarePartition
end FLRW
