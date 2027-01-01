import FLRW.Graph.Coordinates

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}

namespace GraphData
variable (g : M.GraphData P s b η A)

include g in
lemma Y_norm (h : HBound b 0 W A) (j : ℕ) :
    ‖M.Y P W j‖ ≤ opCost M b A*logScale j*‖P.project j W‖ := by
  obtain ⟨hw,hW⟩ := peak_bound h g.lower
  exact (M.phaseOp (M.transition j) W).le_of_opNorm_le
    (phase_norm M hw hW (abs_of_nonneg (M.transition_nn j)).le) _

include g in
lemma Y_inverse (h : HBound b 0 W A) (j : ℕ) :
    ‖P.project j W‖ ≤ opCost M b A*logScale j*‖M.Y P W j‖ := by
  obtain ⟨hw,hW⟩ := peak_bound h g.lower
  have hm : ‖M.transferOp 0 W (M.transition j)‖ ≤ opCost M b A*logScale j :=
    phase_norm M ((M.R_bounded _ _).mpr hw) (by rw [M.R_supNorm];exact hW)
      (by rw [zero_sub,abs_neg,abs_of_nonneg (M.transition_nn j)])
  have he : M.transferOp 0 W (M.transition j) (M.Y P W j) = P.project j W :=
    DFunLike.congr_fun ((M.transfer_phase hw 0 (M.transition j)).trans
      (M.phaseOp_zero hw)) (P.project j W)
  have hh := (M.transferOp 0 W (M.transition j)).le_of_opNorm_le hm (M.Y P W j)
  rwa [he] at hh

lemma weighted_BY (h : HBound b 0 W A) (hj : 1 ≤ j) (r : ℝ) :
    bandWeight s r j*‖M.B P W j-M.Y P W j‖ ≤ g.D*FLRW.margin (3*η) r j := by
  refine (mul_le_mul_of_nonneg_left (g.BY h hj) (bandWeight_pos s r j).le).trans_eq ?_
  rw [mul_left_comm,weighted_margin]

include g in
lemma weighted_Y (h : HBound b 0 W A) (j : ℕ) (r : ℝ) :
    bandValue s r (M.Y P W) j ≤ opCost M b A*bandValue s (r+1) (bands P W) j := by
  refine (mul_le_mul_of_nonneg_left (g.Y_norm h j) (bandWeight_pos s r j).le).trans_eq ?_
  rw [bandValue,bandWeight_next,bands]
  ring

include g in
lemma weighted_proj (h : HBound b 0 W A) (j : ℕ) (r : ℝ) :
    bandValue s (r-1) (bands P W) j ≤ opCost M b A*bandValue s r (M.Y P W) j := by
  refine (mul_le_mul_of_nonneg_left (g.Y_inverse h j) (bandWeight_pos s (r-1) j).le).trans_eq ?_
  rw [bandValue,← bandWeight_prev s r j]
  ring

lemma forward (h : HBound b 0 W A) (r : ℝ) :
    BandMajor s r (r+1) (3*η) r (opCost M b A) g.D (M.B P W) (bands P W) := by
  intro j hj
  have h1 := g.weighted_BY h hj r
  have h2 := g.weighted_Y h j r
  have h3 := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (M.B P W j) (M.Y P W j))
    (bandWeight_pos s r j).le
  unfold bandValue at *
  linarith only [h1,h2,h3]

lemma reverse (h : HBound b 0 W A) (r : ℝ) :
    BandMajor s (r-1) r (3*η) r (opCost M b A) (opCost M b A*g.D) (bands P W) (M.B P W) := by
  intro j hj
  refine (g.weighted_proj h j r).trans ?_
  have h1 := g.weighted_BY h hj r
  have h3 := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (M.Y P W j) (M.B P W j))
    (bandWeight_pos s r j).le
  rw [norm_sub_rev] at h3
  rw [mul_assoc (opCost M b A) g.D,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (opCost_pos M b g.size).le
  unfold bandValue
  linarith only [h1,h3]

end GraphData
end FLRW.Model
