import FLRW.Late.Comparison
import FLRW.Early.Comparison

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

theorem LowBounds.late_compare (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (hk : SquareDecay (M.lateRate U) K) (hj : 1 ≤ j)
    (hs : M.laterCost U D C K * δ^M.k ≤ 1/2)
    (hy : y ∈ Icc (M.transition j) (bandEnd A j)) :
    ‖M.compensated P a j W y‖ ≤ 2*‖zPath P a j (M.transition j)‖ +
        2*(M.laterError U D C*M.laterTail s η δ A j) ∧
      ‖M.compensated P a j W y-zPath P a j (M.transition j)‖ ≤
        2*(M.laterCost U D C K * δ^M.k)*‖zPath P a j (M.transition j)‖+
        2*(M.laterError U D C*M.laterTail s η δ A j) := by
  rw [← h.comp_start P j]
  have h1 := (M.laterCost_pos U he.cost hc.pos hk).le
  have h2 := (M.laterError_pos U he.cost hc.pos).le
  exact Late.vector_absorb ((h.comp_cont P j).mono (fun _ ht => (M.transition_nn j).trans ht.1))
    (mul_nonneg h1 (rpow_nonneg h.nonneg _)) hs
    (mul_nonneg h2 (M.laterTail_nn _ _ h.nonneg _ _))
    (fun _ hX _ ht => h.vector_bound he hc hk hj ht hX) hy

lemma earlier_le_later (M : Model d) (s η : ℝ) (hd : 0 ≤ δ) (ha : 2/M.σ ≤ A) (j : ℕ) :
    M.earlierTail s η δ A j ≤ M.laterTail s η δ A j := by
  have hb := (M.transition_nn j).trans (end_ge ha j)
  unfold earlierTail laterTail
  exact mul_le_mul_of_nonneg_left (by nlinarith) (M.bandTail_nn _ _ hd _)

lemma later_le (M : Model d) (s : ℝ) (ha : 2/M.σ ≤ A) (he : 0 < η) :
    ∃ B, 0 < B ∧ ∀ {δ : ℝ}, 0 ≤ δ → ∀ j, M.laterTail s η δ A j ≤ B*M.bandTail s η δ j := by
  have ha' := (div_pos (by norm_num) M.σ_pos).le.trans ha
  obtain ⟨B,hb,h⟩ := scale_power ha' (show 0 < 2*η by positivity) (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨B,hb,?_⟩
  intro δ hδ j
  have hh := h j
  rw [rpow_two] at hh
  refine (mul_le_mul_of_nonneg_left hh (M.bandTail_nn s (3*η) hδ j)).trans_eq ?_
  unfold bandTail
  rw [show -(s+η) = -(s+3*η)+2*η by ring,rpow_add (freq_pos _)]
  ring

end FLRW.Model
