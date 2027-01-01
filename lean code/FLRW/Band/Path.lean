import FLRW.Band.RealPower

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {D : ℝ}

def zPath (P : SquarePartition d) (a : Amplitude d) (j : ℕ) : Amplitude d :=
  fun y => P.project j (a y)

def bandForce (M : Model d) (P : SquarePartition d) (a : Amplitude d) (j : ℕ) (y : ℝ) :=
  P.realProj j (M.forcing y (a y))

def zSlope (M : Model d) (P : SquarePartition d) (a : Amplitude d) (j : ℕ) (y : ℝ) :=
  M.lam • M.source (time y) (M.bandForce P a j y)

theorem LowBounds.projected_rhs (h : M.LowBounds b U δ a W) (P : SquarePartition d)
    (j : ℕ) (hy : 0 ≤ y) :
    P.project j (M.rhs y (a y)) = M.zSlope P a j y := by
  rw [P.project_rhs j hy,M.critical_rate h.critical]
  rfl

theorem LowBounds.z_cont (h : M.LowBounds b U δ a W) (P : SquarePartition d) (j : ℕ) :
    ContinuousOn (zPath P a j) forwardTime :=
  (P.op j).continuous.comp_continuousOn h.traj.continuous

theorem LowBounds.z_deriv (h : M.LowBounds b U δ a W) (P : SquarePartition d)
    (j : ℕ) (hy : 0 < y) : HasDerivAt (zPath P a j) (M.zSlope P a j y) y := by
  rw [← h.projected_rhs P j hy.le]
  exact ((P.op j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y
    (h.traj.deriv (by rw [forwardTime,interior_Ici]; exact hy))

lemma LowBounds.force_diff (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j)) :
    ‖M.bandForce P a j y - M.DN (M.disp y (a y)) (M.disp y (zPath P a j y))‖ ≤
       D * M.bandTail s (3*η) δ j := by
  have hr := ((h.traj.mem hy.1).half (h.traj.regular.half M))
  have hp := (h.peak.atTime hy.1).disp
  rw [← norm_complexify,map_sub,M.DN_eq hp,bandForce,P.realProj_eq,zPath,← P.project_disp j hy.1 hr,
    P.realProj_eq]
  exact h.power he hj hy

end FLRW.Model
