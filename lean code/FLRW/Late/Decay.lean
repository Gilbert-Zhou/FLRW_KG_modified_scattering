import FLRW.Late.Calculation

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open FLRW.Taylor FLRW.Periodic
open Complex (I)
variable {z : ℂ} {v : CField d}

def lateRate (M : Model d) (U : LowConstants) := min M.σ (M.coeffRate U)
lemma lateRate_pos (M : Model d) (U : LowConstants) : 0 < M.lateRate U :=
  lt_min M.σ_pos (M.coeffRate_pos U)

lemma oscScale_from (M : Model d) (j : ℕ) (y : ℝ) :
    M.oscScale j y = exp (-M.σ*(y-M.transition j)) := by
  calc
    _ = M.oscScale j (M.transition j)*exp (-M.σ*(y-M.transition j)) := by
      rw [oscScale,oscScale,mul_assoc,← exp_add]
      congr 2
      ring
    _ = _ := by rw [M.oscScale_end,one_mul]

lemma from_transition (hy : M.transition j ≤ y) (h : M.lateRate U ≤ c) :
    exp (-c*y) ≤ exp (-M.lateRate U*(y-M.transition j)) := by
  have h0 := M.transition_nn j
  have h1 := M.lateRate_pos U
  exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h (h0.trans hy)])

lemma lateWeight_le (U : LowConstants) (hy : M.transition j ≤ y) :
    M.lateWeight j (M.coeffRate U) y ≤ 2*exp (-M.lateRate U*(y-M.transition j)) := by
  rw [lateWeight,oscScale_from,two_mul]
  exact add_le_add (from_transition hy (min_le_right _ _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
      (sub_nonneg.mpr hy)))

lemma late_fast_le (U : LowConstants) (hy : M.transition j ≤ y) :
    exp (-y) ≤ exp (-M.lateRate U*(y-M.transition j)) := by
  have h : M.lateRate U ≤ 1 := (min_le_right _ _).trans (M.coeffRate_le U)
  simpa using from_transition hy h

structure SquareDecay (c K : ℝ) : Prop where
  pos : 0 < K
  decay : ∀ r ≥ (0:ℝ), (1+r)^2 * exp (-c*r) ≤ K * exp (-(c/2)*r)

theorem square_decay (hc : 0 < c) : ∃ K, SquareDecay c K := by
  obtain ⟨K,hK,h⟩ := logWeight_le_power (half_pos hc) 2
  refine ⟨K,hK,?_⟩
  intro r hr
  have hh := h (exp r) (one_le_exp_iff.mpr hr)
  rw [Real.log_exp,rpow_two,Real.rpow_def_of_pos (exp_pos r),log_exp] at hh
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add]
  congr 2
  ring

lemma shifted_acc (hc : 0 < c) (x y : ℝ) :
    Accumulation x y (fun t => exp (-(c/2)*(t-x))) (1/(c/2)) := by
  refine Accumulation.decreasing (b:=fun t => exp (-(c/2)*(t-x))) ?_ (half_pos hc)
    (by simp) (exp_pos _).le
  intro t
  have h := (((hasDerivAt_id' t).sub_const x).const_mul (-(c/2))).exp
  rw [mul_one,mul_comm (exp _)] at h
  exact h

end FLRW.Model
