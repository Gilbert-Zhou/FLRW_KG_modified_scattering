import FLRW.Wave.NormTransfer

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)
variable {f w : ℕ → CField d} {F : ℕ → Amplitude d} {Δ : ℕ → ℝ}

lemma forward_seq (g : M.GraphData P s b η U.poly) (hb : Suborder d s b₁)
    (h : ∀ n, M.LowBounds b U (Δ n) (F n) (w n)) (hs : ∀ n, Δ n ≤ q.size)
    (hi : ∀ n, F n 0 = f n)
    (hf : ∀ n, InH s r (f n)) (ht : HTendsto s r f atTop u)
    (hw : HTendsto b 0 w atTop W) : M.TerminalLimit P s r b₁ w W := by
  have ho := GraphData.opCost_pos M b U.poly_pos
  have he := q.err_pos
  have ha (n) : BandMajor s r r η r (3/2) q.err (M.B P (w n)) (bands P (f n)) := by
    rw [← hi n]
    exact (q.forward (h n) (hs n) r).weaken (mul_le_of_le_one_right he.le
      ((h n).delta_power.trans (h n).unit))
  have hy (n) : BandMajor s (r-1) r η r (GraphData.opCost M b U.poly*(3/2))
      (GraphData.opCost M b U.poly*q.err) (bands P (w n)) (bands P (f n)) := by
    rw [← hi n]
    exact (q.forward_W g (h n) (hs n) r).weaken (mul_le_of_le_one_right
      (mul_pos ho he).le ((h n).delta_power.trans (h n).unit))
  have ht' := ht.bandTight hf P
  have hu := BandMajor.tight hy g.eta ht'
  have hh := hu.h_limit (hw.L2 ((by positivity : (0:ℝ) ≤ d/2).trans_lt g.lower))
  exact TerminalLimit.of_tight (BandMajor.tight ha g.eta ht') hb.1
    (fun n => (P.plancherel.mpr (hu.finite n)).lower hb.2 _) (hh.lower hb.2 0)

lemma backward_seq (hη : 0 < η) (hb : 0 < b)
    (h : ∀ n, M.LowBounds b U (Δ n) (F n) (w n)) (hs : ∀ n, Δ n ≤ q.size)
    (hw : M.TerminalLimit P s r b₁ w W)
    (ht : HTendsto b 0 (fun n => F n 0) atTop u) :
    HTendsto s r (fun n => F n 0) atTop u := by
  have he := q.err_pos
  have ha (n) : BandMajor s r r η r 2 (2*q.err)
      (bands P (F n 0)) (M.B P (w n)) :=
    (q.backward (h n) (hs n) r).weaken (mul_le_of_le_one_right
      (by positivity) ((h n).delta_power.trans (h n).unit))
  exact (BandMajor.tight ha hη hw.tight).h_limit (ht.L2 hb)

end ComparisonData
end FLRW.Model
