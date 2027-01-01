import FLRW.Moving.Near

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}

lemma damp_band (hc : 0 < c) (hs : s+η ≤ c*A) (hy : bandEnd A j ≤ y) :
    exp (-c*y) ≤ freq j^(-(s+η)) := by
  rw [Real.rpow_def_of_pos (freq_pos j),exp_le_exp]
  unfold bandEnd at hy
  linarith only [mul_le_mul_of_nonneg_left hy hc.le,mul_le_mul_of_nonneg_right hs (logFreq_nn j)]

lemma LowBounds.weak_rotation (h : M.LowBounds b U δ a W) (hy : 0 ≤ y)
    (ht : t ∈ Icc 0 y) :
    ‖M.R (t-y) (a y)-M.R t W‖ ≤ M.transferCost U*(1+y)*(U.err*δ^M.p*exp (-U.decay*y)) := by
  have hh := M.R_lipschitz (t-y) (h.peak.atTime hy).amp (h.peaks hy).1
    ((M.R_bounded y W).mpr h.limit_peak.1) (h.peaks hy).2
  rw [M.R_add,sub_add_cancel] at hh
  have hp := M.k_pos
  have hr := U.radius_pos
  have ht' := coord_time ht
  refine hh.trans (mul_le_mul ?_ (h.error y hy) (norm_nonneg _)
    (mul_nonneg (M.transferCost_pos U).le (by positivity)))
  unfold transferCost
  linarith only [hy,show 0 ≤ |M.κ| * M.k*U.radius^M.k by positivity,
    mul_le_mul_of_nonneg_left ht' (show 0 ≤ |M.κ| * M.k*U.radius^M.k by positivity)]

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

lemma rotating_errors (h : M.LowBounds b U δ a W) (hη : 0 < η) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ s+η ≤ c*q.A ∧
      ∀ {y t : ℝ}, 0 ≤ y → t ∈ Icc 0 y →
        ‖M.R (t-y) (a y)-M.R t W‖ ≤ K*exp (-c*y) := by
  let ε := min (U.decay/2) (η/q.A)
  have he : 0 < ε := lt_min (half_pos U.decay_pos) (div_pos hη q.Apos)
  have he1 : ε ≤ U.decay/2 := min_le_left _ _
  have he2 := (le_div_iff₀ q.Apos).mp (show ε ≤ η/q.A from min_le_right _ _)
  obtain ⟨C,hc,hC⟩ := logWeight_le_power he 1
  have hd := U.err_pos
  have hl := M.transferCost_pos U
  have hu := rpow_le_one h.nonneg h.unit M.p_pos.le
  refine ⟨U.decay-ε,M.transferCost U*C*U.err,by linarith,by positivity,
    by linarith [q.damp],?_⟩
  intro y t hy ht
  have h1 := hC (exp y) (one_le_exp_iff.mpr hy)
  rw [log_exp,rpow_one,Real.rpow_def_of_pos (exp_pos _),log_exp] at h1
  refine (h.weak_rotation hy ht).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 hl.le)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le hu) (exp_pos _).le)
      (by have := h.nonneg; positivity) (by positivity)).trans_eq ?_
  rw [show -(U.decay-ε)*y = y*ε + (-U.decay*y) by ring,exp_add]
  ring

lemma far_E (h : M.LowBounds b U δ a W) (hη : 0 < η) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ s+η ≤ c*q.A ∧
      ∀ {y : ℝ} {j : ℕ}, bandEnd q.A j ≤ y → ‖(M.movingB P a y-M.B P W) j‖ ≤ K*exp (-c*y) := by
  obtain ⟨c,K,hc,hK,hA,h'⟩ := q.rotating_errors h hη
  refine ⟨c,K,hc,hK,hA,?_⟩
  intro y j hy
  have ht := (q.start j).trans hy
  have ht' := M.transition_nn j
  rw [Pi.sub_apply,movingB,moving_time,min_eq_right ht,Model.B,← P.project_sub]
  exact (P.project_norm_le _ _).trans (h' (ht'.trans ht) ⟨ht',ht⟩)

end ComparisonData
end FLRW.Model
