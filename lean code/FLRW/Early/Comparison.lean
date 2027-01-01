import FLRW.Early.Joined

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {D x t : ℝ}

theorem LowBounds.early_compare (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (ha : 2/M.σ ≤ A) (hj : 1 ≤ j)
    (hs : M.earlierCost U D C * δ^M.k ≤ 1/2)
    (hy : y ∈ Icc 0 (M.transition j)) :
    ‖zPath P a j y‖ ≤ 2*‖zPath P a j 0‖ + 2*(M.earlierError U D C*M.earlierTail s η δ A j) ∧
      |‖zPath P a j y‖ - ‖zPath P a j 0‖| ≤
        2*(M.earlierCost U D C * δ^M.k)*‖zPath P a j 0‖+
        2*(M.earlierError U D C*M.earlierTail s η δ A j) := by
  have h1 := (M.earlierCost_pos U he.cost hc.pos).le
  have h2 := (M.earlierError_pos U he.cost hc.pos).le
  have hf : ContinuousOn (fun t => ‖zPath P a j t‖) (Icc 0 (M.transition j)) :=
    (h.z_cont P j).norm.mono (fun _ ht => ht.1)
  exact Early.on_compact hf (M.transition_nn j) (fun _ _ => norm_nonneg _)
    (mul_nonneg h1 (rpow_nonneg h.nonneg _)) hs
    (mul_nonneg h2 (M.earlierTail_nn _ _ h.nonneg ha j))
    (fun _ hn hX _ hx _ ht => h.early_energy he hc ha hj hn hX hx ht) hy

theorem early_uniform (M : Model d) {b : ℝ}
    (params : M.BandParameters s b₁ b S γ ζ η) (U : LowConstants)
    (P : SquarePartition d) (ha : 2/M.σ ≤ A) :
    ∃ D C, M.BandLinearization P s b η A U.poly D ∧ M.CoeffEstimate U C ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ ε → ∀ {a : Amplitude d} {W : CField d},
      M.LowBounds b U δ a W → ∀ {j : ℕ}, 1 ≤ j → ∀ y ∈ Icc 0 (M.transition j),
      |‖zPath P a j y‖ - ‖zPath P a j 0‖| ≤
        2*(M.earlierCost U D C * δ^M.k)*‖zPath P a j 0‖+
        2*(M.earlierError U D C*M.earlierTail s η δ A j) := by
  obtain ⟨D,he⟩ := params.lin P ((div_pos (by norm_num) M.σ_pos).le.trans ha) U.poly_pos
  obtain ⟨C,hC⟩ := M.coefficient U
  have hp := M.earlierCost_pos U he.cost hC.pos
  have hk := M.k_pos
  let ε := ((1/2)/(M.earlierCost U D C))^(M.k⁻¹)
  refine ⟨D,C,he,hC,ε,by unfold ε; positivity,?_⟩
  intro δ hδ hε a W h j hj y hy
  have hs : M.earlierCost U D C * δ^M.k ≤ 1/2 := by
    rw [mul_comm,← le_div_iff₀ hp]
    refine (rpow_le_rpow hδ hε hk.le).trans_eq ?_
    unfold ε
    rw [← rpow_mul (by positivity),inv_mul_cancel₀ hk.ne',rpow_one]
  exact (h.early_compare he hC ha hj hs hy).2

end FLRW.Model
