import FLRW.Graph.Inclusions

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

lemma weighted (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j) (r : ℝ) :
    |bandValue s r (bands P (a 0)) j-bandValue s r (M.B P W) j| ≤
      bandValue s r (bands P (a 0)) j / 2 + (q.err*δ^M.p)*FLRW.margin η r j := by
  have hh := mul_le_mul_of_nonneg_left (q.compare_half h hs hj) (bandWeight_pos s r j).le
  rw [bandValue,bandValue,bands,← mul_sub,abs_mul,abs_of_pos (bandWeight_pos _ _ _),
    abs_sub_comm,← weighted_margin s η r j]
  unfold bandTail at hh
  linarith only [hh]

theorem summable (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hη : 0 < η) (r : ℝ) :
    InH s r (a 0) ↔ BandFinite s r (M.B P W) := by
  have he : Summable (fun n => ((q.err*δ^M.p)*FLRW.margin η r (n+1))^2) := by
    simp only [mul_pow]
    exact (margin_sum hη r).mul_left _
  have hh := FLRW.band_summable_iff
    (a:=fun n => bandValue s r (bands P (a 0)) (n+1))
    (b:=fun n => bandValue s r (M.B P W) (n+1))
    (fun _ => bandValue_nonneg _ _ _ _) (fun _ => bandValue_nonneg _ _ _ _)
    (fun n => q.weighted h hs (Nat.succ_pos n) r) he
  simp only [bandValue_sq] at hh
  exact P.plancherel.trans hh

lemma forward (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (r : ℝ) :
    BandMajor s r r η r (3/2) (q.err*δ^M.p) (M.B P W) (bands P (a 0)) := by
  intro j hj
  linarith only [(abs_le.mp (q.weighted h hs hj r)).1]

lemma backward (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (r : ℝ) :
    BandMajor s r r η r 2 (2*q.err*δ^M.p) (bands P (a 0)) (M.B P W) := by
  intro j hj
  linarith only [(abs_le.mp (q.weighted h hs hj r)).2]

lemma forward_Y (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (r : ℝ) :
    BandMajor s r r η r (3/2) (q.err*δ^M.p) (M.Y P W) (bands P (a 0)) := by
  intro j hj
  have ht := (le_add_of_nonneg_right (norm_nonneg _)).trans (q.compare_Y h hs hj)
  have hl := (abs_le.mp ht).2
  have hg := mul_le_mul_of_nonneg_right (q.small h.nonneg hs).1 (norm_nonneg (P.project j (a 0)))
  have hh : ‖M.Y P W j‖ ≤ 3/2*‖P.project j (a 0)‖+q.err*M.bandTail s η δ j := by
    linarith only [hl,hg]
  have hm := mul_le_mul_of_nonneg_left hh (bandWeight_pos s r j).le
  rw [bandValue,bandValue,bands,← weighted_margin s η r j]
  unfold bandTail at hm
  linarith only [hm]

end ComparisonData
end FLRW.Model
