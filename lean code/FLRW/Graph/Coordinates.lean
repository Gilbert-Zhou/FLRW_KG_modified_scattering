import FLRW.Graph.Metric
import FLRW.Squares.Major
import FLRW.Late.Terminal

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}

/-- Constants on a full lower-order Sobolev ball. -/
structure GraphData (M : Model d) (P : SquarePartition d) (s b η A : ℝ) where
  D : ℝ
  size : 0 < A
  lower : (d:ℝ)/2 < b
  eta : 0 < η
  lin : M.BandLinearization P s b η (4/M.σ) A D

lemma BandParameters.graph (h : M.BandParameters s b₁ b S γ ζ η)
    (P : SquarePartition d) (ha : 0 < A) : Nonempty (M.GraphData P s b η A) := by
  obtain ⟨D,hD⟩ := h.lin P (show 0 ≤ 4/M.σ from div_nonneg (by norm_num) M.σ_pos.le) ha
  exact ⟨⟨D,ha,h.2.2.1,h.eta,hD⟩⟩

lemma logScale_one (j : ℕ) : 1 ≤ logScale j :=
  le_add_of_nonneg_right (logFreq_nn j)

lemma transition_window (M : Model d) (j : ℕ) :
    |M.transition j| ≤ bandEnd (4/M.σ) j := by
  rw [abs_of_nonneg (M.transition_nn j)]
  exact end_ge (div_le_div_of_nonneg_right (by norm_num) M.σ_pos.le) _

namespace GraphData
variable (g : M.GraphData P s b η A)

def peak (d : ℕ) (b A : ℝ) := embeddingConst d b*A

lemma peak_bound (h : HBound b 0 W A) (hb : (d:ℝ)/2 < b) :
    Bounded W ∧ supNorm W ≤ peak d b A := by
  obtain ⟨hw,hb⟩ := h.1.bounded hb
  exact ⟨hw,hb.trans (mul_le_mul_of_nonneg_left h.2 (embeddingConst_nonneg _ _))⟩

def opCost (M : Model d) (b A : ℝ) :=
  1+|M.κ| * M.k*(2/M.σ)*(peak d b A)^M.k

lemma opCost_pos (M : Model d) (b : ℝ) (ha : 0 < A) : 0 < opCost M b A := by
  have := M.σ_pos
  have := M.k_pos
  have := embeddingConst_nonneg d b
  unfold opCost peak
  positivity

lemma phase_norm (M : Model d) (h : Bounded W) (hw : supNorm W ≤ peak d b A)
    (ht : |t| ≤ M.transition j) :
    ‖M.phaseOp t W‖ ≤ opCost M b A*logScale j := by
  have hk := M.k_pos
  have hp := (supNorm_nonneg _).trans hw
  have hσ := M.σ_pos
  have h0 := logFreq_nn j
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ |M.κ| * M.k by positivity)) (rpow_nonneg hp M.k)
  refine (M.phaseOp_le t h hw).trans ?_
  rw [M.transition_eq] at h1
  unfold opCost logScale
  linarith only [h0,h1,show 0 ≤ |M.κ| * M.k*(2/M.σ)*(peak d b A)^M.k by positivity]

lemma error (h : HBound b 0 W A) (hj : 1 ≤ j) (ht : |t| ≤ bandEnd (4/M.σ) j) :
    ‖P.project j (M.R t W)-M.phaseOp t W (P.project j W)‖ ≤
      g.D*freq j^(-(s+3*η)) := by
  have hb := (abs_nonneg _).trans ht
  have hu : HBound b 0 W (A*1*(1+bandEnd (4/M.σ) j)^3) := by
    rw [mul_one]
    exact h.mono (le_mul_of_one_le_right g.size.le (one_le_pow₀ (by linarith)))
  simpa only [phaseOp,bandTail,Real.one_rpow,one_mul] using g.lin.rot hj zero_le_one le_rfl hu ht

lemma BY (h : HBound b 0 W A) (hj : 1 ≤ j) :
    ‖M.B P W j-M.Y P W j‖ ≤ g.D*freq j^(-(s+3*η)) :=
  g.error h hj (M.transition_window j)

end GraphData
end FLRW.Model
