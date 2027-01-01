import FLRW.Graph.Adjacent
import FLRW.Squares.Shift

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}

namespace GraphData
variable (g : M.GraphData P s b η A)
variable {i : ℕ} {f : ℕ → CField d}

def nearValue (g : M.GraphData P s b η A) (r : ℝ) (W : CField d) (i : ℕ) :=
  stepCost M b A*bandValue s r (M.B P W) i +
    ((1+stepCost M b A)*g.D)*FLRW.margin (3*η) r i

lemma weighted_adjacent (h : HBound b 0 W A) (hi : 1 ≤ i) (h1 : i ≤ j+1)
    (h2 : j ≤ i+1) (hc : 0 ≤ C) (hw : bandWeight s r j ≤ C*bandWeight s r i) :
    bandWeight s r j*‖P.project i (M.R (M.transition j) W)‖ ≤ C*g.nearValue r W i := by
  refine (mul_le_mul hw (g.adjacent h hi h1 h2) (norm_nonneg _)
    (mul_nonneg hc (bandWeight_pos _ _ _).le)).trans_eq ?_
  rw [nearValue,bandValue,← weighted_margin s (3*η) r i]
  ring

lemma near_tight (h : BandTight s r (fun k => M.B P (f k))) :
    Squares.Tight (fun k n => g.nearValue r (f k) (n+1)^2) := by
  let E := (1+stepCost M b A)*g.D
  have hp := g.eta
  have ht := (Squares.Tight.const (marginSq_nn (3*η) r)
    (margin_sum (by positivity : 0 < 3*η) r)).mul (show 0 ≤ 2*E^2 by positivity)
  refine ((Squares.Tight.mul h (show 0 ≤ 2*(stepCost M b A)^2 by positivity)).add ht).of_le
    (fun _ _ => sq_nonneg _) ?_
  intro k n
  change (_ + E * _)^2 ≤ _ * bandTerm s r (M.B P (f k)) n + _ * marginSq (3*η) r n
  rw [← bandValue_sq,marginSq]
  linarith only [sq_nonneg (stepCost M b A*bandValue s r (M.B P (f k)) (n+1) -
    E*FLRW.margin (3*η) r (n+1))]

lemma three_sq {u v w x : ℝ} (hu : 0 ≤ u) (h : u ≤ C*v+C*w+C*x) :
    u^2 ≤ 3*C^2*(v^2+w^2+x^2) := by
  refine (pow_le_pow_left₀ hu h 2).trans ?_
  linarith only [sq_nonneg (C*v-C*w),sq_nonneg (C*w-C*x),sq_nonneg (C*x-C*v)]

include g in
theorem change_partition (Q : SquarePartition d) (hf : ∀ n, HBound b 0 (f n) A)
    (h : BandTight s r (fun n => M.B P (f n))) : BandTight s r (fun n => M.B Q (f n)) := by
  obtain ⟨C,hc,hw⟩ := bandWeight_adjacent s r
  refine (g.near_tight h).triple (show 0 ≤ 3*C^2 by positivity)
    (fun _ _ => bandTerm_nonneg _ _ _ _) ?_
  filter_upwards [P.overlap_norm Q] with n hn k
  rw [← bandValue_sq]
  refine three_sq (bandValue_nonneg _ _ _ _) ?_
  have hl {i : ℕ} (hi : 1 ≤ i) (h1 : i ≤ n+2+1) (h2 : n+2 ≤ i+1) :=
    g.weighted_adjacent (hf k) hi h1 h2 hc.le (hw h1 h2)
  have hm := mul_le_mul_of_nonneg_left (hn (M.R (M.transition (n+2)) (f k)))
    (bandWeight_pos s r (n+2)).le
  rw [mul_add,mul_add] at hm
  exact hm.trans (add_le_add (add_le_add (hl (i:=n+1) (by omega) (by omega) (by omega))
    (hl (i:=n+2) (by omega) (by omega) (by omega)))
    (hl (i:=n+3) (by omega) (by omega) (by omega)))

end GraphData
end FLRW.Model
