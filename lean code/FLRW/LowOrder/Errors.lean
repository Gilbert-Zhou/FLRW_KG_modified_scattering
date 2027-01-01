import FLRW.Critical.Directions

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}

namespace CriticalEstimates
variable {E : M.CriticalEstimates s b η}

lemma Ends.low_L2 (h : E.Ends K δ a W) (hk : 1 ≤ K) (hd : 0 ≤ δ) (hy : 0 ≤ y) :
    ‖a y-M.R y W‖ ≤ E.pairCost K * δ^M.p * exp (-(M.ρ s 0-3*η)*y) := by
  have h0 : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,E.bpos.le⟩
  have he := (h.error y hy 0 h0).mono (mul_le_mul_of_nonneg_right
    (E.end_scale hk hd h0) (exp_pos _).le)
  have hx : 1+M.k*(1-0/s) = M.p := by rw [zero_div,sub_zero,mul_one,k]; ring
  simpa only [hNorm_basic,hx] using he.2

lemma Ends.low_error (h : E.Ends K δ a W) (hk : 1 ≤ K) (hd : 0 ≤ δ)
    (hu : K*δ ≤ 1) (hy : 0 ≤ y) :
    HBound b 0 (a y-M.R y W) (E.endCost * δ * exp (-M.margin s b*y)) := by
  have hx : b ∈ Icc 0 b := ⟨E.bpos.le,le_rfl⟩
  have h1 := M.loss_pos hx.1 E.sub.2
  have h2 := zero_lt_one.trans_le hk
  have h3 := E.end_pos
  have h4 := E.rate.margin_le E.spos (le_refl b)
  exact (h.error y hy b hx).mono (mul_le_mul (mul_le_of_le_one_right (by positivity)
    (rpow_le_one (by positivity) hu h1.le))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h4) hy))
    (exp_pos _).le (by positivity))

lemma Ends.low_amplitude (h : E.Ends K δ a W) (hk : 1 ≤ K) (hd : 0 ≤ δ)
    (hu : K*δ ≤ 1) (hy : 0 ≤ y) :
    Bounded (a y-M.R y W) ∧ supNorm (a y-M.R y W) ≤
      (embeddingConst d b*E.endCost) * δ * exp (-M.margin s b*y) := by
  simpa only [mul_assoc] using (h.low_error hk hd hu hy).sup E.sub.1

end CriticalEstimates
end FLRW.Model
