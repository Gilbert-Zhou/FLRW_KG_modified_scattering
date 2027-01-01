import FLRW.Sylvester.Quadratic

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Sylvester
open Complex (I)

def LowConstants.radius (U : LowConstants) := U.peak+U.tr
lemma LowConstants.radius_pos (U : LowConstants) : 0 < U.radius :=
  add_pos U.peak_pos U.tr_pos

lemma LowBounds.limit_peak (h : M.LowBounds b U δ a W) :
    Bounded W ∧ supNorm W ≤ U.radius*δ := by
  obtain ⟨h1,_,h3⟩ := h.track 0 le_rfl
  have h2 := (le_add_of_nonneg_right (supNorm_nonneg _)).trans h3
  rw [M.R_zero] at h1 h2
  rw [mul_zero,exp_zero,mul_one] at h2
  have h0 := h.peak.atTime (show (0:ℝ) ≤ 0 from le_rfl)
  have hn := h0.amp.sub h1
  rw [sub_sub_cancel] at hn
  exact ⟨hn.1,hn.2.trans ((add_le_add h0.amp_le h2).trans_eq (add_mul _ _ _).symm)⟩

lemma LowBounds.pow_unit (h : M.LowBounds b U δ a W) : δ^M.k ≤ 1 :=
  rpow_le_one h.nonneg h.unit M.k_pos.le

def fastPrimitive (M : Model d) (W : CField d) (t : ℝ) :=
  M.timeFactor t • M.primOp W t

def fastResidual (M : Model d) (W : CField d) (t : ℝ) :=
  M.timeFactor t • (M.slowOp W t - M.primOp W t)

def totalOp (M : Model d) (W : CField d) (t : ℝ) :=
  M.meanOp W t + M.fastOp W t

lemma totalOp_ae (M : Model d) (hW : Bounded W) (t : ℝ) (u : CField d) :
    (M.totalOp W t u : Space d → ℂ) =ᵐ[volume] fun x =>
      M.forcingD (phase M.κ M.k t (W x)) (M.fastAngle t) (u x) := by
  have h1 : Continuous (M.movingMean t) := slice_cont M.movingMean_cont t
  have h2 : Continuous (M.fastD (M.fastAngle t) t) := slice_cont M.fastD_cont t
  filter_upwards [df_ae h1 hW u,df_ae h2 hW u,Lp.coeFn_add (M.meanOp W t u)
    (M.fastOp W t u)] with x ha hb he
  rw [totalOp,add_apply,he,Pi.add_apply,meanOp,fastOp,ha,hb,movingMean,fastD,oscillatoryD,
    sub_apply,meanD,add_comm,sub_add_cancel]

theorem fastPrimitive_deriv (M : Model d) (hW : Bounded W) (t : ℝ) :
    HasDerivAt (M.fastPrimitive W) (M.fastOp W t + M.fastResidual W t) t := by
  have h := (M.timeFactor_deriv t).smul (M.primOp_deriv hW t)
  rw [smul_add,smul_smul,M.timeFactor_mul,one_smul,neg_smul] at h
  convert h using 1
  all_goals first | rfl | (rw [fastResidual,smul_sub]; abel)

end FLRW.Model
