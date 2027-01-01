import FLRW.Wave.NormData

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)
variable (N : NormData P s r b₁)

def graphCost := 2*(3/2)*N.top + 2*(q.err*N.low)*marginNorm η r

def downCost :=
  2*(GraphData.opCost M b U.poly*(3/2))*N.top +
    2*(GraphData.opCost M b U.poly*q.err*N.low)*marginNorm η r

def fwdScale :=
  N.low*(2*N.down*(U.poly*N.low + q.downCost N)) + q.graphCost N

def bwdScale :=
  2*N.top*(U.poly + (2*2*1+2*(2*q.err)*marginNorm η r))

lemma scale_pos : 0 < q.fwdScale N ∧ 0 < q.bwdScale N := by
  have := N.top_bound.pos
  have := N.down_bound.pos
  have := N.low_pos
  have := q.err_pos
  have := GraphData.opCost_pos M b U.poly_pos
  have := U.poly_pos
  have hm : 0 ≤ marginNorm η r := Real.sqrt_nonneg _
  unfold fwdScale downCost graphCost bwdScale
  constructor <;> positivity

theorem forward_norm (g : M.GraphData P s b η U.poly)
    (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (ha : InH s r (a 0)) (hd : δ ≤ N.low*hNorm s r (a 0)) :
    W ∈ (M.Terminal P s r b₁).carrier ∧
    (M.Terminal P s r b₁).dist W 0 ≤ q.fwdScale N * hNorm s r (a 0) := by
  have hp := h.nonneg
  have he := q.err_pos
  have ho := GraphData.opCost_pos M b U.poly_pos
  have ht := P.plancherel.mp ha
  have hN := N.top_bound.bands_bound ha
  have hf := q.forward h hs r
  have hy := q.forward_W g h hs r
  have hb := (q.summable h hs g.eta r).mp ha
  have hδ := h.delta_power.trans hd
  have h1 : bandNorm s r (M.B P W) ≤ q.graphCost N * hNorm s r (a 0) :=
    hf.scaled g.eta (by norm_num) (by positivity) ht hN (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ he.le)
  have h2 : bandNorm s (r-1) (bands P W) ≤ q.downCost N * hNorm s r (a 0) :=
    hy.scaled g.eta (by positivity) (by positivity) ht hN (by
      rw [mul_assoc (_*_) N.low]; exact mul_le_mul_of_nonneg_left hδ (by positivity))
  have h3 := N.down_to_low (hy.finite g.eta ht)
  have h0 := (h.end_L2 ((by positivity : (0:ℝ) ≤ d/2).trans g.lower.le)).1
  have h4 := h0.trans (mul_le_mul_of_nonneg_left hd U.poly_pos.le)
  refine ⟨⟨h3.1,hb⟩,?_⟩
  rw [terminal_dist_zero,fwdScale,add_mul]
  refine add_le_add (h3.2.trans ?_) h1
  rw [mul_assoc N.low,mul_assoc (2*N.down),add_mul,mul_assoc U.poly]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h4 h2)
    (mul_nonneg zero_le_two N.down_bound.pos.le)) N.low_pos.le

theorem backward_norm (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hη : 0 < η) (hb : 0 ≤ b)
    (hw : W ∈ (M.Terminal P s r b₁).carrier)
    (hd : δ ≤ (M.Terminal P s r b₁).dist W 0) :
    HBound s r (a 0) (q.bwdScale N * (M.Terminal P s r b₁).dist W 0) := by
  have hp := h.nonneg
  have he := q.err_pos
  have hf := q.backward h hs r
  have hv := (q.summable h hs hη r).mpr hw.2
  have ht := (N.top_bound.h_bound (P.plancherel.mp hv))
  have hw' : bandNorm s r (M.B P W) ≤ 1*(M.Terminal P s r b₁).dist W 0 := by
    rw [one_mul,terminal_dist_zero];exact le_add_of_nonneg_left (hNorm_nonneg _ _ _)
  have hl := hf.scaled (D':=2*q.err) hη zero_le_two (by positivity) hw.2 hw'
    (mul_le_mul_of_nonneg_left (h.delta_power.trans hd) (by positivity))
  have h0 := (h.end_L2 hb).2.trans (mul_le_mul_of_nonneg_left hd U.poly_pos.le)
  refine ⟨hv,ht.trans ?_⟩
  rw [bwdScale,mul_assoc (2*N.top),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h0 hl) (mul_nonneg zero_le_two N.top_bound.pos.le)

end ComparisonData
end FLRW.Model
