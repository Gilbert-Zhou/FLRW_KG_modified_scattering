import FLRW.Scaled.Slice

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}

lemma exp_decay_power (hc : 0 < c) (hz : 0 < Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ≥ (1:ℝ), exp (-c*y) ≤ C*y^(-Z) := by
  obtain ⟨K,hk,hK⟩ := logWeight_le_power hc Z
  refine ⟨K,hk,?_⟩
  intro y hy
  have hp := zero_lt_one.trans_le hy
  have h := hK (exp y) (one_le_exp_iff.mpr hp.le)
  rw [log_exp,rpow_def_of_pos (exp_pos _),log_exp] at h
  rw [rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right ((rpow_le_rpow hp.le
      (le_add_of_nonneg_left zero_le_one) hz.le).trans h) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add,show y*c+-c*y = 0 by ring,exp_zero,mul_one]

lemma clipped_rotation_error (M : Model d) (hb : (d:ℝ)/2 < b) (hw : InH b 0 W)
    (hz : 0 < Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ≥ (1:ℝ),
      ‖M.R y W-M.R y (clip (y^(Z+1)) W)‖ ≤ C*y^(-Z) := by
  let L := embeddingConst d b*hNorm b 0 W
  have hl : 0 ≤ L := mul_nonneg (embeddingConst_nonneg d b) (hNorm_nonneg _ _ _)
  let A := 1+|M.κ| * M.k * L^M.k
  have hk := M.k_pos
  have ha : 0 < A := by unfold A; positivity
  have hn := hNorm_nonneg b 0 W
  refine ⟨1+A*hNorm b 0 W,by positivity,?_⟩
  intro y hy
  have h0 := zero_lt_one.trans_le hy
  have hb' : 1 < b := by linarith [M.d_ge]
  have hp := hw.bound.sup hb
  have hw' := (clip_bound (y^(Z+1)) hw).sup hb
  have he := M.R_lipschitz y hp.1 hp.2 hw'.1 hw'.2
  have hA : 1+|M.κ| * M.k * |y| * L^M.k ≤ A*y := by
    rw [abs_of_pos h0]
    unfold A
    linarith
  have hr := clip_error (show 0 < y^(Z+1) by positivity) (by linarith : 0 ≤ b) hw
  rw [← rpow_mul h0.le] at hr
  have ht : y^((Z+1) * (-b)) ≤ y^(-Z-1) :=
    rpow_le_rpow_of_exponent_le hy (by nlinarith)
  refine he.trans ((mul_le_mul hA (hr.trans (mul_le_mul_of_nonneg_right ht hn))
    (norm_nonneg _) (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [rpow_sub h0,rpow_one]
  field_simp

/-- The precision Z is chosen first. The cutoff exponent is Z+1, before the
two exponents provided by the sharp composition theorem. -/
theorem LowBounds.smooth_model (h : M.LowBounds b U δ a W) (hs : M.Regular s)
    (hw : InH s r W) (hz : 0 < Z) :
    ∃ S C K : ℝ, ∃ f : Amplitude d, s < S ∧ 0 < C ∧ 0 < K ∧
      ∀ y ≥ (1:ℝ), HBound S 0 (f y) (C*y^S) ∧ ‖a y-f y‖ ≤ K*y^(-Z) := by
  obtain ⟨q,S,hq,hS,_,hB⟩ := M.scaled_rotation hs (by positivity : 0 < Z+1)
  have hw' := hw.lower hq.2 0
  obtain ⟨C,hc,hC⟩ := hB 1 _ zero_le_one (hNorm_nonneg _ _ W : 0 ≤ hNorm q 0 W)
  obtain ⟨D,hd,hD⟩ := clipped_rotation_error M hq.1 hw' hz
  obtain ⟨E,he,hE⟩ := exp_decay_power U.decay_pos hz
  have hu := U.err_pos
  have hδ := h.nonneg
  refine ⟨S,C,U.err*δ^M.p*E+D,fun y => M.R y (clip (y^(Z+1)) W),hS,hc,by positivity,?_⟩
  intro y hy
  refine ⟨hC y hy _ (by rw [one_mul];exact clip_support _ _) (clip_bound _ hw'),?_⟩
  rw [add_mul,mul_assoc (U.err*δ^M.p)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (M.R y W) _).trans (add_le_add
    ((h.error y (by linarith)).trans (mul_le_mul_of_nonneg_left (hE y hy) (by positivity)))
    (hD y hy))

end FLRW.Model
