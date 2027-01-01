import FLRW.Late.Uniform

noncomputable section
open Real Set Filter Topology
namespace FLRW.Late

lemma joined {E : Type*} [NormedAddCommGroup E] (u v w Y B : E) :
    |‖Y‖-‖u‖|+‖B-Y‖ ≤ |‖v‖-‖u‖|+‖w-v‖+(‖w-Y‖+‖B-Y‖) := by
  have h1 := abs_le.mp (abs_norm_sub_norm_le w v)
  have h2 := abs_le.mp (abs_norm_sub_norm_le w Y)
  have h3 := abs_le.mp (le_refl |‖v‖-‖u‖|)
  have : |‖Y‖-‖u‖| ≤ |‖v‖-‖u‖|+‖w-v‖+‖w-Y‖ :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

lemma joined' {E : Type*} [NormedAddCommGroup E] (u Y B : E) :
    |‖B‖-‖u‖| ≤ |‖Y‖-‖u‖|+‖B-Y‖ := by
  have h1 := abs_le.mp (abs_norm_sub_norm_le B Y)
  have h2 := abs_le.mp (le_refl |‖Y‖-‖u‖|)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end FLRW.Late


open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open FLRW.Taylor FLRW.Periodic
open Complex (I)
variable {z : ℂ} {v : CField d}
namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

theorem compare_Y (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j) :
    |‖M.Y P W j‖-‖P.project j (a 0)‖|+‖M.B P W j-M.Y P W j‖ ≤
      q.gain*δ^M.k*‖P.project j (a 0)‖+q.err*M.bandTail s η δ j := by
  have h1 := (q.early h hs hj (right_mem_Icc.mpr (M.transition_nn j))).2
  have h2 := (q.late h hs hj (right_mem_Icc.mpr (end_ge q.scale j))).2
  have h3 := q.terminal_error h hj
  refine (Late.joined _ _ _ _ _).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq ?_)
  unfold gain err zPath
  ring

theorem compare_B (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j) :
    |‖M.B P W j‖-‖P.project j (a 0)‖| ≤
      q.gain*δ^M.k*‖P.project j (a 0)‖+q.err*M.bandTail s η δ j :=
  (Late.joined' _ _ _).trans (q.compare_Y h hs hj)

theorem compare_half (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j) :
    |‖M.B P W j‖-‖P.project j (a 0)‖| ≤
      1/2*‖P.project j (a 0)‖+q.err*M.bandTail s η δ j :=
  (q.compare_B h hs hj).trans (add_le_add
    (mul_le_mul_of_nonneg_right (q.small h.nonneg hs).1 (norm_nonneg _)) le_rfl)

def supCost := 6+6*q.ee+2*q.leCost

lemma supCost_pos : 0 < q.supCost := by
  have := q.ee_pos
  have := q.le_pos
  unfold supCost
  positivity

theorem sup_estimate (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hx : x ∈ Icc 0 (M.transition j)) (hy : y ∈ Icc (M.transition j) (bandEnd q.A j)) :
    ‖zPath P a j x‖+‖M.compensated P a j W y‖ ≤
      q.supCost * (‖P.project j (a 0)‖+M.bandTail s η δ j) := by
  refine (add_le_add (q.early h hs hj hx).1 (q.late h hs hj hy).1).trans ?_
  have he := q.ee_pos
  have hl := q.le_pos
  unfold supCost zPath
  linarith only [mul_nonneg (show 0 ≤ 6*q.ee+2*q.leCost by positivity)
    (norm_nonneg (P.project j (a 0))), M.bandTail_nn s η h.nonneg j]

end ComparisonData
end FLRW.Model
