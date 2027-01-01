import FLRW.Wave.Quantitative

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

lemma forward_W (g : M.GraphData P s b η U.poly)
    (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (r : ℝ) :
    BandMajor s (r-1) r η r (GraphData.opCost M b U.poly*(3/2))
      (GraphData.opCost M b U.poly*q.err*δ^M.p) (bands P W) (bands P (a 0)) := by
  intro j hj
  have hw := h.poly.terminal.mono (mul_le_of_le_one_right U.poly_pos.le h.unit)
  refine (g.weighted_proj hw j r).trans ((mul_le_mul_of_nonneg_left
    (q.forward_Y h hs r j hj) (GraphData.opCost_pos M b U.poly_pos).le).trans_eq ?_)
  ring

end ComparisonData

lemma LowBounds.delta_power (h : M.LowBounds b U δ a W) : δ^M.p ≤ δ :=
  rpow_le_self_of_le_one h.nonneg h.unit M.power.le

lemma LowBounds.end_L2 (h : M.LowBounds b U δ a W) (hb : 0 ≤ b) :
    ‖W‖ ≤ U.poly*δ ∧ ‖a 0‖ ≤ U.poly*δ := by
  have hi := h.poly.amplitude 0 le_rfl
  rw [add_zero,one_pow,mul_one] at hi
  exact ⟨(norm_le_hNorm h.poly.terminal.1 hb).trans h.poly.terminal.2,
    (norm_le_hNorm hi.1 hb).trans hi.2⟩

end FLRW.Model
