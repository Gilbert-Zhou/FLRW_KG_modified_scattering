import FLRW.Band.Path

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {D : ℝ}

lemma LowBounds.zSlope_onBand (h : M.LowBounds b U δ a W) (P : SquarePartition d)
    (hj : 1 ≤ j) (hy : 0 ≤ y) : OnBand j (M.zSlope P a j y) := by
  rw [← h.projected_rhs P j hy]
  exact P.onBand hj _

lemma bandForce_onBand (M : Model d) (P : SquarePartition d) (a : Amplitude d)
    (hj : 1 ≤ j) (y : ℝ) : OnBand j (complexify (M.bandForce P a j y)) := by
  rw [bandForce,P.realProj_eq]
  exact P.onBand hj _

def bandLinear (M : Model d) (a : Amplitude d) (j : ℕ) (y : ℝ) (z : CField d) :=
  M.lam • Q d j (M.source (time y) (M.DN (M.disp y (a y)) (M.disp y z)))

def bandRemainder (M : Model d) (P : SquarePartition d) (a : Amplitude d) (j : ℕ) (y : ℝ) :=
  M.lam • Q d j (M.source (time y)
    (M.bandForce P a j y - M.DN (M.disp y (a y)) (M.disp y (zPath P a j y))))

lemma LowBounds.z_eq (h : M.LowBounds b U δ a W) (P : SquarePartition d)
    (hj : 1 ≤ j) (hy : 0 ≤ y) :
    M.zSlope P a j y = M.bandLinear a j y (zPath P a j y) + M.bandRemainder P a j y := by
  have hx := (h.zSlope_onBand P hj hy).fixed
  rw [zSlope,show Q d j (M.lam • M.source (time y) (M.bandForce P a j y)) = _ from
    ((Q d j).restrictScalars ℝ).map_smul M.lam (M.source (time y) (M.bandForce P a j y))] at hx
  change M.lam • Q d j (M.source (time y) (M.bandForce P a j y)) = M.zSlope P a j y at hx
  rw [bandRemainder,M.source_sub,map_sub,smul_sub,hx,bandLinear]
  abel

theorem LowBounds.z_equation (h : M.LowBounds b U δ a W) (P : SquarePartition d)
    (hj : 1 ≤ j) (hy : 0 < y) :
    HasDerivAt (zPath P a j) (M.bandLinear a j y (zPath P a j y) +
      M.bandRemainder P a j y) y := by
  rw [← h.z_eq P hj hy.le]
  exact h.z_deriv P j hy

theorem LowBounds.remainder (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j)) :
    ‖M.bandRemainder P a j y‖ ≤ |M.lam| * (√M.energyBound / M.m) * D * M.bandTail s (3*η) δ j := by
  have hp := M.mass
  have ht := time_nonneg hy.1
  rw [bandRemainder,norm_smul,Real.norm_eq_abs,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Q_contraction _ _).trans ?_) (abs_nonneg _)
  exact ((M.source_spec ht _).force_L2 ht).trans
    (mul_le_mul_of_nonneg_left (h.force_diff he hj hy) (by positivity))

end FLRW.Model
