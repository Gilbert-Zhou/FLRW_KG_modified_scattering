import FLRW.Sylvester.Mean

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Sylvester
open Complex (I)

/-- Normalized Sylvester solution. The factor 1 / oscScale is placed
outside this operator in the quadratic primitive. -/
def diagonal (M : Model d) (j : ℕ) (W : CField d) (t : ℝ) :=
  solve M.omegaHi (M.freqOp j t) (antiPart d (M.meanOp W t))

def diagonalRate (M : Model d) (j : ℕ) (W : CField d) (t : ℝ) :=
  solveRate M.omegaHi (M.freqOp j t) (M.freqOpRate j t)
    (antiPart d (M.meanOp W t)) (antiPart d (M.meanRate W t))

lemma freqGap (hy : M.firstTime j ≤ y) : Gap M.omegaLo M.omegaHi (M.freqOp j y) :=
  ⟨M.omegaLo_pos,M.omegaHi_pos,M.omegaLo_le,freqOp_contract hy⟩

theorem diagonal_deriv (hy : M.firstTime j ≤ y) (hW : Bounded W) :
    HasDerivAt (M.diagonal j W) (M.diagonalRate j W y) y :=
  (freqGap hy).derivative (M.freqOp_deriv j y)
    ((antiPart d).hasFDerivAt.comp_hasDerivAt y (M.mean_deriv hW y))

theorem diagonal_eq (hy : M.firstTime j ≤ y) (W : CField d) (v : CField d) :
    M.freqOp j y (M.diagonal j W y v) + M.diagonal j W y (M.freqOp j y v) =
      antiPart d (M.meanOp W y) v :=
  DFunLike.congr_fun ((freqGap hy).eqn (antiPart d (M.meanOp W y))) v

lemma freq_J (M : Model d) (j : ℕ) (y : ℝ) :
    M.freqOp j y * J d = J d * M.freqOp j y :=
  ContinuousLinearMap.ext (fun _ => M.freqOp_complex j y I _)

lemma diagonal_anti (hy : M.firstTime j ≤ y) (W v : CField d) :
    M.diagonal j W y (J d v) = -J d (M.diagonal j W y v) :=
  DFunLike.congr_fun ((freqGap hy).solve_anti (M.freq_J j y) (anti_anti (M.meanOp W y))) v

lemma diagonal_norm (hy : M.firstTime j ≤ y) (W : CField d) :
    ‖M.diagonal j W y‖ ≤ (2*M.omegaLo)⁻¹ * ‖M.meanOp W y‖ :=
  ((freqGap hy).solve_norm (antiPart d (M.meanOp W y))).trans
    (mul_le_mul_of_nonneg_left (anti_norm _) (by have := M.omegaLo_pos; positivity))

lemma diagonalRate_norm (hy : M.firstTime j ≤ y) (W : CField d) :
    ‖M.diagonalRate j W y‖ ≤ (2*M.omegaLo)⁻¹ *
      (‖M.meanRate W y‖ + 2*(M.omegaHi*M.α)*‖M.diagonal j W y‖) := by
  refine ((freqGap hy).rate_norm (M.freqOpRate j y)
    (antiPart d (M.meanOp W y)) (antiPart d (M.meanRate W y))).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (anti_norm _)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (M.freqOpRate_norm j y)
      (by norm_num)) (norm_nonneg _))) (by have := M.omegaLo_pos; positivity)

end FLRW.Model
