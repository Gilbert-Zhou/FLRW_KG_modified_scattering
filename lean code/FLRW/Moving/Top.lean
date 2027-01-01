import FLRW.Moving.PhysicalBand

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)
variable {p : Path d}

lemma position_limit (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hp : M.BandParameters s b₁ b S γ ζ η) (hi : InH s r (a 0))
    (he : M.AmplitudeOf p a) : FieldLimit s (r-1) (M.positionError p W) := by
  obtain ⟨c,K,hc,hk,hf⟩ := h.position_decay he
  let A := max q.A ((s+η)/c)
  have ha : q.A ≤ A := le_max_left _ _
  have hA : s+η ≤ c*A := (div_le_iff₀' hc).mp (le_max_right _ _)
  obtain ⟨B,hb,hB⟩ := q.extended_rotation h hs hp ha
  obtain ⟨C,hC,hC'⟩ := q.uniform_G h hs hp.eta
  refine field_limit (M:=M) (P:=P) hp.eta hi h.nonneg (q.Apos.trans_le ha)
    hc hk hA ?_ hf
  have ho := M.obsFactor_pos
  refine ⟨M.obsFactor*(C+B)+B,by positivity,?_⟩
  intro j hj y hy
  have h1 := hC' hj hy.1
  rw [P.project_sub] at h1
  have h2 := hB hj hy
  have h3 := (norm_le_norm_sub_add _ _).trans (add_le_add h1 h2)
  refine (h.position_project he P hj hy.1).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h3 ho.le) h2).trans_eq ?_)
  ring

theorem top_convergence (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hp : M.BandParameters s b₁ b S γ ζ η) (hi : InH s r (a 0))
    (he : M.AmplitudeOf p a) : M.TopConvergence s r P p a W := by
  have h1 := q.moving_limit h hs hp.eta hi
  have h2 := q.profile_limit h hs hp.eta hi
  have h3 := q.difference_limit h hs hp.eta hi
  have h4 := q.position_limit h hs hp hi he
  refine ⟨fun y hy => ⟨h1.1 y hy,h2.1 y hy,h3.1 y hy,h4.1 y hy⟩,?_⟩
  simpa only [zero_add,positionError] using (((h1.2.add h2.2).add h3.2).add h4.2)

end ComparisonData
end FLRW.Model
