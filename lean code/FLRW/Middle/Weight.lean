import FLRW.Middle.Cost

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Sylvester
open Complex (I)
open Middle

def middleWeight (M : Model d) (j : ℕ) (c y : ℝ) :=
  exp (-c*y)+M.speedScale j y+(M.oscScale j y)⁻¹

def middleIntegral (M : Model d) (c : ℝ) := 1/c + 1/(2*M.α) + 1/M.σ

lemma middleIntegral_pos (M : Model d) (hc : 0 < c) : 0 < M.middleIntegral c := by
  have := M.α_pos
  have := M.σ_pos
  unfold middleIntegral
  positivity

lemma middleWeight_pos (M : Model d) (j : ℕ) (c y : ℝ) : 0 < M.middleWeight j c y := by
  have := M.speedScale_pos j y
  have := M.oscScale_pos j y
  unfold middleWeight
  positivity

lemma middleWeight_simple (M : Model d) (j : ℕ) (c y : ℝ) :
    M.speedScale j y ≤ M.middleWeight j c y := by
  have := inv_pos.mpr (M.oscScale_pos j y)
  unfold middleWeight
  linarith [exp_pos (-c*y)]

lemma middleWeight_controls (hc : c ≤ 1) (hy : 0 ≤ y) (M : Model d) (j : ℕ) :
    exp (-y)+(M.oscScale j y)⁻¹ ≤ M.middleWeight j c y := by
  have hh := Real.exp_le_exp.mpr (show -y ≤ -c*y by nlinarith)
  exact add_le_add (hh.trans (le_add_of_nonneg_right (M.speedScale_pos j y).le)) le_rfl

lemma middleWeight_acc (hc : 0 < c) (hx : M.firstTime j ≤ x) (hy : y ≤ M.transition j) :
    Accumulation x y (M.middleWeight j c) (M.middleIntegral c) := by
  have hx0 := (M.firstTime_nn j).trans hx
  have h1 : Accumulation x y (fun t => exp (-c*t)) (1/c) := by
    refine Accumulation.decreasing (b:=fun t => exp (-c*t)) (x:=x) (y:=y) ?_ hc (exp_le_one_iff.mpr (by nlinarith)) (exp_pos _).le
    intro t
    have h := ((hasDerivAt_id' t).const_mul (-c)).exp
    rw [mul_one,mul_comm (exp _)] at h
    exact h
  have h2 := Accumulation.decreasing (M.speedScale_deriv j) (mul_pos (by norm_num) M.α_pos)
    (M.speedScale_le hx) (M.speedScale_pos j y).le
  have h3 := Accumulation.exponential (M.invScale_deriv j) M.σ_pos
    (inv_nonneg.mpr (M.oscScale_pos j x).le) (inv_le_one_of_one_le₀ (M.oscScale_ge hy))
  exact (h1.add h2).add h3

end FLRW.Model
