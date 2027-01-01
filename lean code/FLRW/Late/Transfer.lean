import FLRW.Late.PhaseOp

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

/-- Differential taking a tangent vector at time t back to time s. -/
def transferOp (M : Model d) (s : ℝ) (W : CField d) (t : ℝ) :=
  M.phaseOp (s-t) (M.R t W)

lemma transfer_self (M : Model d) (hW : Bounded W) (s : ℝ) :
    M.transferOp s W s = 1 := by
  rw [transferOp,sub_self,M.phaseOp_zero ((M.R_bounded _ _).mpr hW)]

lemma transfer_comp (M : Model d) (hW : Bounded W) (s t y : ℝ) :
    M.transferOp s W t * M.transferOp t W y = M.transferOp s W y := by
  have he := M.phaseOp_comp ((M.R_bounded y _).mpr hW) (s-t) (t-y)
  rw [M.R_add,sub_add_cancel,sub_add_sub_cancel] at he
  exact he

lemma transfer_phase (M : Model d) (hW : Bounded W) (s t : ℝ) :
    M.transferOp s W t * M.phaseOp t W = M.phaseOp s W := by
  rw [transferOp,M.phaseOp_comp hW,sub_add_cancel]

lemma phase_transfer (M : Model d) (hW : Bounded W) (y : ℝ) :
    M.phaseOp y W * M.transferOp 0 W y = 1 := by
  have hh := M.transfer_comp hW y 0 y
  rw [M.transfer_self hW,show M.transferOp y W 0 = M.phaseOp y W by
    rw [transferOp,sub_zero,R_zero]] at hh
  exact hh

lemma phase_unit (M : Model d) (hW : Bounded W) (y : ℝ) : IsUnit (M.phaseOp y W) :=
  ⟨⟨M.phaseOp y W,M.transferOp 0 W y,M.phase_transfer hW y,
    (M.transfer_phase hW 0 y).trans (M.phaseOp_zero hW)⟩,rfl⟩

lemma transfer_inverse (M : Model d) (hW : Bounded W) (s y : ℝ) :
    M.transferOp s W y = M.phaseOp s W * Ring.inverse (M.phaseOp y W) := by
  conv_rhs => lhs;rw [← M.transfer_phase hW s y]
  rw [mul_assoc,Ring.mul_inverse_cancel _ (M.phase_unit hW y),mul_one]

lemma transfer_diff (M : Model d) (hW : Bounded W) (s y : ℝ) :
    DifferentiableAt ℝ (M.transferOp s W) y := by
  rw [show M.transferOp s W = (fun t => M.phaseOp s W * Ring.inverse (M.phaseOp t W))
    from funext (M.transfer_inverse hW s)]
  exact ((M.phaseOp_deriv hW y).differentiableAt.inverse
    (M.phase_unit hW y)).const_mul (M.phaseOp s W)

theorem transfer_deriv (M : Model d) (hW : Bounded W) (s y : ℝ) :
    HasDerivAt (M.transferOp s W) (-(M.transferOp s W y * M.meanOp W y)) y := by
  have h := (M.transfer_diff hW s y).hasDerivAt
  have hc := h.mul (M.phaseOp_deriv hW y)
  have he : M.transferOp s W * (fun t => M.phaseOp t W) =
      (fun _ => M.phaseOp s W) := funext (M.transfer_phase hW s)
  rw [he] at hc
  have h0 := hc.unique (hasDerivAt_const y (M.phaseOp s W))
  have h1 := congrArg (fun T : ROp d => T * M.transferOp 0 W y) h0
  rw [add_mul,zero_mul,mul_assoc,mul_assoc, mul_assoc,M.phase_transfer hW,mul_one,mul_one] at h1
  rw [eq_neg_of_add_eq_zero_left h1] at h
  exact h

end FLRW.Model
