import FLRW.Coarse.Arbitrary

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

def coarseCost (K : ℝ) := q.nearCost + q.chainCost + (U.err+K)
lemma coarseCost_pos (hk : 0 < K) : 0 < q.coarseCost K := add_pos
  (add_pos q.nearCost_pos q.chainCost_pos) (add_pos U.err_pos hk)

lemma coarse (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hk : M.BandBounds P s b η U.poly 1 K) (hη : 0 < η) (hy : 0 ≤ y) :
    ‖P.project j (a y)‖ ≤ q.coarseCost K*(1+y)*‖P.project j (a 0)‖ +
      q.coarseCost K*(1+y)^M.paraOrder*M.bandTail s η δ j := by
  have hp := q.nearCost_pos
  have hc := q.chainCost_pos
  have hu := U.err_pos
  have he := hk.pos
  have hg := M.bandSize_nn P s η h.nonneg a j
  have hb := M.bandTail_nn s η h.nonneg j
  have ha : 1+y ≤ (1+y)^M.paraOrder :=
    Real.self_le_rpow_of_one_le (by linarith) M.paraOrder_one
  have h1 : ‖P.project j (a y)‖ ≤
      (q.nearCost+q.chainCost)*(1+y)*M.bandSize P s η δ a j +
      (U.err+K)*(1+y)^M.paraOrder*M.bandTail s η δ j := by
    have h2 : 0 ≤ (U.err+K)*(1+y)^M.paraOrder*M.bandTail s η δ j := by positivity
    rcases le_total y (bandEnd q.A j) with ht|ht
    · exact (q.near_bound h hs hj ⟨hy,ht⟩).trans (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.le)
          (by positivity)) hg) h2)
    exact (q.far_bound h hs hj hk hη ht).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hp.le) (by positivity)) hg)
      (mul_le_mul_of_nonneg_left (M.bandTail_antitone s h.nonneg j (by linarith)) (by positivity)))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (add_pos hp hc).le) hb
  have h3 : 0 ≤ (U.err+K)*(1+y)*‖P.project j (a 0)‖ := by positivity
  unfold bandSize at h1
  unfold coarseCost
  linarith only [h1,h2,h3]

lemma compact_major (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hk : M.BandBounds P s b η U.poly 1 K) (hη : 0 < η) (hy : y ∈ Icc 0 R) (r : ℝ) :
    BandMajor s r r η r (q.coarseCost K*(1+R)) (q.coarseCost K*(1+R)^M.paraOrder*δ^M.p)
      (bands P (a y)) (bands P (a 0)) := by
  intro j hj
  have hc := q.coarseCost_pos hk.pos
  have hy0 := hy.1
  have h1 := (q.coarse h hs hj hk hη hy.1).trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy.2)
      hc.le) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_le_rpow
      (by positivity) (add_le_add le_rfl hy.2) M.paraOrder_pos.le) hc.le)
      (M.bandTail_nn s η h.nonneg j)))
  refine (mul_le_mul_of_nonneg_left h1 (bandWeight_pos s r j).le).trans_eq ?_
  rw [bandValue,bands,← weighted_margin s η r j,bandTail]
  ring

end ComparisonData
end FLRW.Model
