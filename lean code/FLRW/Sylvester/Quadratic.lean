import FLRW.Sylvester.Diagonal

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Sylvester
open Complex (I)

def gyro (M : Model d) (j : ℕ) (t : ℝ) (v : CField d) :=
  M.oscScale j t • J d (M.freqOp j t v)

def meanPrimitive (M : Model d) (j : ℕ) (W : CField d) (t : ℝ) :=
  (M.oscScale j t)⁻¹ • (J d * M.diagonal j W t)

def meanPrimitiveRate (M : Model d) (j : ℕ) (W : CField d) (t : ℝ) :=
  (M.oscScale j t)⁻¹ •
    (J d * (M.σ • M.diagonal j W t + M.diagonalRate j W t))

lemma gyro_skew (M : Model d) (j : ℕ) (t : ℝ) (u : CField d) :
    inner ℝ u (M.gyro j t u) = 0 := by
  have h : inner ℝ (J d u) (M.freqOp j t u) = inner ℝ u (J d (M.freqOp j t u)) := by
    rw [← M.freqOp_symmetric,J_apply,M.freqOp_complex,real_inner_comm]
    rfl
  rw [J_skew] at h
  rw [gyro,real_inner_smul_right,show inner ℝ u (J d (M.freqOp j t u)) = 0 by linarith,mul_zero]

lemma invScale_deriv (M : Model d) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun y => (M.oscScale j y)⁻¹) (M.σ*(M.oscScale j t)⁻¹) t := by
  have hp := M.oscScale_pos j t
  have h := (M.oscScale_deriv j t).inv hp.ne'
  convert h using 1
  field_simp

lemma meanPrimitive_deriv (hy : M.firstTime j ≤ y) (hW : Bounded W) :
    HasDerivAt (M.meanPrimitive j W) (M.meanPrimitiveRate j W y) y := by
  have ht := (diagonal_deriv hy hW).const_mul (J d)
  have h := (M.invScale_deriv j y).smul ht
  suffices he : M.meanPrimitiveRate j W y =
      (M.σ*(M.oscScale j y)⁻¹) • (J d*M.diagonal j W y) +
      (M.oscScale j y)⁻¹ • (J d*M.diagonalRate j W y) by
    rw [he,add_comm]
    exact h
  apply ContinuousLinearMap.ext
  intro v
  change (M.oscScale j y)⁻¹ • J d (M.σ • M.diagonal j W y v + M.diagonalRate j W y v) =
    (M.σ*(M.oscScale j y)⁻¹) • J d (M.diagonal j W y v) +
    (M.oscScale j y)⁻¹ • J d (M.diagonalRate j W y v)
  rw [map_add,map_smul,smul_add,smul_smul,mul_comm]

theorem mean_cancel (hy : M.firstTime j ≤ y) (hW : Bounded W) (u : CField d) :
    inner ℝ (M.gyro j y u) (M.meanPrimitive j W y u) +
    inner ℝ u (M.meanPrimitive j W y (M.gyro j y u)) = inner ℝ u (M.meanOp W y u) := by
  have hp := (M.oscScale_pos j y).ne'
  have h1 : M.meanPrimitive j W y (M.gyro j y u) = M.diagonal j W y (M.freqOp j y u) := by
    change (M.oscScale j y)⁻¹ • J d (M.diagonal j W y
      (M.oscScale j y • J d (M.freqOp j y u))) = _
    rw [map_smul,map_smul,inv_smul_smul₀ hp,diagonal_anti hy,map_neg,J_sq,neg_neg]
  rw [h1,← M.mean_anti_inner hW,← diagonal_eq hy,inner_add_right]
  congr 1
  change inner ℝ (M.oscScale j y • J d (M.freqOp j y u))
    ((M.oscScale j y)⁻¹ • J d (M.diagonal j W y u)) = _
  rw [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ hp,J_inner,
    M.freqOp_symmetric]

end FLRW.Model
