import FLRW.Band.Accumulation

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {D x : ℝ}

lemma earlyFactor_end (M : Model d) (j : ℕ) :
    M.earlyFactor j (M.firstTime j) = 1 := by
  rw [earlyFactor,firstTime,mul_div_cancel₀ _ M.α_pos.ne',exp_log (freq_pos _),
    div_self (freq_pos _).ne']

lemma earlyFactor_deriv (M : Model d) (j : ℕ) (t : ℝ) :
    HasDerivAt (M.earlyFactor j) (M.α * M.earlyFactor j t) t := by
  have h := ((hasDerivAt_id' t).const_mul M.α).exp.div_const (freq j)
  rw [mul_one,mul_comm (exp _),mul_div_assoc] at h
  exact h

lemma early_acc (M : Model d) (x : ℝ) (hy : y ≤ M.firstTime j) :
    Accumulation x y (M.earlyFactor j) (1/M.α) := by
  refine Accumulation.exponential (M.earlyFactor_deriv j) M.α_pos
    (M.earlyFactor_pos j x).le ?_
  rw [← M.earlyFactor_end j]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hy M.α_pos.le)) (freq_pos j).le

lemma LowBounds.first_diff (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (ha : 2/M.σ ≤ A) (hj : 1 ≤ j)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ M.firstTime j)
    (hX : ∀ t ∈ Icc x y, ‖zPath P a j t‖ ≤ X) :
    ‖zPath P a j y - zPath P a j x‖ ≤
      M.gainCost U * δ^M.k * X * (1/M.α) + M.tailCost D * M.bandTail s (3*η) δ j * (y-x) := by
  have hn := h.nonneg
  have hp := M.gainCost_pos U
  have hX0 := (norm_nonneg _).trans (hX x (left_mem_Icc.mpr hxy))
  apply (((M.early_acc x hy).mul (by positivity : 0 ≤ M.gainCost U * δ^M.k * X)).add
    (Accumulation.const x y (M.tailCost D * M.bandTail s (3*η) δ j))).change hxy
    ((h.z_cont P j).mono (fun _ ht => hx.trans ht.1))
    (fun _ ht => h.z_deriv P j (hx.trans_lt ht.1))
  intro t ht
  have ht' : t ∈ Icc 0 (bandEnd A j) := ⟨hx.trans ht.1.le,ht.2.le.trans
    (hy.trans ((M.firstTime_le _).trans (end_ge ha _)))⟩
  refine (h.slope_le he hj ht').trans (add_le_add ?_ le_rfl)
  rw [mul_right_comm _ X]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    (hX t (Ioo_subset_Icc_self ht)) (norm_nonneg _) (mul_nonneg (by positivity)
      (M.earlyFactor_pos j t).le)

end FLRW.Model
