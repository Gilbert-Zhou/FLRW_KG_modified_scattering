import FLRW.Middle.Mean
import FLRW.Middle.Weight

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

def corrCost (M : Model d) (U : LowConstants) :=
  M.pfCost U + M.rfCost U + M.mdCost U + M.mrCost U

lemma corr_dominates (M : Model d) (U : LowConstants) :
    M.pfCost U + M.mdCost U ≤ M.corrCost U ∧ M.rfCost U + M.mrCost U ≤ M.corrCost U := by
  unfold corrCost
  constructor <;> linarith [M.pfCost_pos U,M.mdCost_pos U,M.rfCost_pos U,M.mrCost_pos U]

lemma corrCost_pos (M : Model d) (U : LowConstants) : 0 < M.corrCost U :=
  (add_pos (M.pfCost_pos U) (M.mdCost_pos U)).trans_le (M.corr_dominates U).1

lemma corr_sum {P Q : ROp d} {p q i z : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : p+q ≤ K) (hd : 0 ≤ δ) (hi : 0 ≤ i) (hz : 0 ≤ z) (he : i+z ≤ X)
    (hP : ‖P‖ ≤ p*δ*i) (hQ : ‖Q‖ ≤ q*δ*z) :
    ‖P+Q‖ ≤ K*δ*X := by
  have hk := (add_pos hp hq).le.trans hs
  refine ((norm_add_le _ _).trans (add_le_add hP hQ)).trans ?_
  exact (show p*δ*i+q*δ*z ≤ K*δ*(i+z) by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : p ≤ K) hd) hi) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : q ≤ K) hd) hz)).trans (mul_le_mul_of_nonneg_left he (by positivity))

lemma LowBounds.boundary_op (h : M.LowBounds b U δ a W)
    (hy : y ∈ Icc (M.firstTime j) (M.transition j)) :
    ‖M.fastPrimitive W y + M.meanPrimitive j W y‖ ≤ M.corrCost U*δ^M.k := by
  have h0 := (M.firstTime_nn j).trans hy.1
  have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr h0)
  have h2 := inv_le_one_of_one_le₀ (M.oscScale_ge hy.2)
  have hd := h.nonneg
  have := M.pfCost_pos U
  have := M.mdCost_pos U
  refine ((norm_add_le _ _).trans (add_le_add
    ((h.pf_norm y).trans (mul_le_of_le_one_right (by positivity) h1))
    ((h.pm_norm hy.1).trans (mul_le_of_le_one_right (by positivity) h2)))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (M.corr_dominates U).1 (by positivity)

lemma LowBounds.corr_norm (h : M.LowBounds b U δ a W)
    (hy : M.firstTime j ≤ y) (hc : c ≤ 1) :
    ‖M.fastPrimitive W y + M.meanPrimitive j W y‖ ≤ M.corrCost U*δ^M.k*M.middleWeight j c y :=
  corr_sum (M.pfCost_pos U) (M.mdCost_pos U) (M.corr_dominates U).1
    (rpow_nonneg h.nonneg _) (exp_pos _).le (inv_pos.mpr (M.oscScale_pos _ _)).le
    (middleWeight_controls hc ((M.firstTime_nn _).trans hy) M j) (h.pf_norm y) (h.pm_norm hy)

lemma LowBounds.corr_rate (h : M.LowBounds b U δ a W)
    (hy : M.firstTime j ≤ y) (hc : c ≤ 1) :
    ‖M.fastResidual W y + M.meanPrimitiveRate j W y‖ ≤ M.corrCost U*δ^M.k*M.middleWeight j c y :=
  corr_sum (M.rfCost_pos U) (M.mrCost_pos U) (M.corr_dominates U).2
    (rpow_nonneg h.nonneg _) (exp_pos _).le (inv_pos.mpr (M.oscScale_pos _ _)).le
    (middleWeight_controls hc ((M.firstTime_nn _).trans hy) M j) (h.rf_norm y) (h.rm_norm hy)

lemma LowBounds.cross_norm (h : M.LowBounds b U δ a W) (j : ℕ) (y c : ℝ)
    (hu : ‖u‖ ≤ X) : ‖M.fastPrimitive W y‖*‖M.gyro j y u‖ ≤
      M.pfCost U*M.omegaHi*(δ^M.k*M.middleWeight j c y*X) := by
  have := h.nonneg
  have := M.pfCost_pos U
  have := M.omegaHi_pos
  refine (mul_le_mul (h.pf_norm y) (M.gyro_norm j y u) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = M.pfCost U*M.omegaHi*(δ^M.k*M.speedScale j y*‖u‖) := by rw [← M.speed_osc]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (M.middleWeight_simple j c y) (by positivity)) hu
      (norm_nonneg _) (mul_nonneg (by positivity) (M.middleWeight_pos _ _ _).le)) (by positivity)

end FLRW.Model
