import FLRW.Late.Last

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

structure ComparisonData (M : Model d) (P : SquarePartition d) (s b η : ℝ) (U : LowConstants) where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  K : ℝ
  scale : 2/M.σ ≤ A
  damp : s+3*η ≤ U.decay*A
  Bpos : 0 < B
  tail : ∀ {δ : ℝ}, 0 ≤ δ → ∀ j, M.laterTail s η δ A j ≤ B*M.bandTail s η δ j
  lin : M.BandLinearization P s b η A U.poly D
  coeff : M.CoeffEstimate U C
  sq : SquareDecay (M.lateRate U) K

theorem BandParameters.comparison (h : M.BandParameters s b₁ b S γ ζ η)
    (P : SquarePartition d) (U : LowConstants) :
    Nonempty (M.ComparisonData P s b η U) := by
  let A := max (2/M.σ) ((s+3*η)/U.decay)
  have ha : 2/M.σ ≤ A := le_max_left _ _
  have hd : s+3*η ≤ U.decay*A := by
    rw [mul_comm U.decay,← div_le_iff₀ U.decay_pos]
    exact le_max_right _ _
  obtain ⟨B,hb,hB⟩ := M.later_le s ha h.eta
  obtain ⟨D,he⟩ := h.lin P ((div_pos (by norm_num) M.σ_pos).le.trans ha) U.poly_pos
  obtain ⟨C,hc⟩ := M.coefficient U
  obtain ⟨K,hk⟩ := square_decay (M.lateRate_pos U)
  exact ⟨⟨A,B,C,D,K,ha,hd,hb,hB,he,hc,hk⟩⟩

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

def ec := M.earlierCost U q.D q.C
def lc := M.laterCost U q.D q.C q.K
def ee := M.earlierError U q.D q.C * q.B
def leCost := M.laterError U q.D q.C * q.B
def te := (M.transferCost U*(U.err+q.D)+q.D)*q.B

lemma ec_pos : 0 < q.ec := M.earlierCost_pos U q.lin.cost q.coeff.pos
lemma lc_pos : 0 < q.lc := M.laterCost_pos U q.lin.cost q.coeff.pos q.sq
lemma ee_pos : 0 < q.ee := mul_pos (M.earlierError_pos U q.lin.cost q.coeff.pos) q.Bpos
lemma le_pos : 0 < q.leCost := mul_pos (M.laterError_pos U q.lin.cost q.coeff.pos) q.Bpos
lemma te_pos : 0 < q.te := mul_pos (add_pos
  (mul_pos (M.transferCost_pos U) (add_pos U.err_pos q.lin.cost)) q.lin.cost) q.Bpos

def gain := 2*q.ec+4*q.lc
def err := 4*q.ee+2*q.leCost+q.te

lemma gain_pos : 0 < q.gain := by
  have := q.ec_pos
  have := q.lc_pos
  unfold gain
  positivity
lemma err_pos : 0 < q.err := by
  have := q.ee_pos
  have := q.le_pos
  have := q.te_pos
  unfold err
  positivity

def size := ((1/2)/q.gain)^(M.k⁻¹)

lemma size_pos : 0 < q.size := by have := q.gain_pos; unfold size; positivity

lemma small (hδ : 0 ≤ δ) (hε : δ ≤ q.size) :
    q.gain*δ^M.k ≤ 1/2 ∧ q.ec*δ^M.k ≤ 1/2 ∧ q.lc*δ^M.k ≤ 1/2 := by
  have hk := M.k_pos
  have hp := q.gain_pos
  have hh : q.gain*δ^M.k ≤ 1/2 := by
    rw [mul_comm,← le_div_iff₀ hp]
    refine (rpow_le_rpow hδ hε hk.le).trans_eq ?_
    unfold size
    rw [← rpow_mul (by positivity),inv_mul_cancel₀ hk.ne',rpow_one]
  have h1 := q.ec_pos
  have h2 := q.lc_pos
  exact ⟨hh,(mul_le_mul_of_nonneg_right (show q.ec ≤ q.gain by unfold gain;linarith)
    (rpow_nonneg hδ _)).trans hh,(mul_le_mul_of_nonneg_right
    (show q.lc ≤ q.gain by unfold gain;linarith) (rpow_nonneg hδ _)).trans hh⟩

end ComparisonData
end FLRW.Model
