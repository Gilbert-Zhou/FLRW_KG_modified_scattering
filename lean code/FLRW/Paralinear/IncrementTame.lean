import FLRW.Paralinear.IncrementHigh
import FLRW.Paralinear.PhaseDisc

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace Model
variable (M : Model d) {S t : ℝ}

lemma phaseD_origin (t : ℝ) : M.phaseD t 0 = ContinuousLinearMap.id ℝ ℂ := by
  simp [phaseD,Real.zero_rpow M.k_pos.ne',phasor]
  ext w <;> simp [smul_apply]

theorem inc_tame (hs : M.CompOrder S) :
    ∃ K : ℝ, 0 < K ∧ ∀ t L : ℝ, 0 ≤ L →
    M.BandTame S L (K * |t| * (1+|t| * L^M.k)^3) (M.incPhase t) (M.incD t) := by
  obtain ⟨B,hb,hB⟩ := M.inc_high hs
  obtain ⟨C,hc,hC⟩ := M.phaseD_disc
  refine ⟨B+C,by positivity,?_⟩
  intro t L hL
  let K := (B+C) * |t| * (1+|t| * L^M.k)^3
  have hk : 0 ≤ K := by unfold K; positivity
  have h0 (z w : ℂ) (hz : ‖z‖ ≤ L) (hw : ‖w‖ ≤ L) :
      ‖M.phaseD t z-M.phaseD t w‖ ≤ K * L^(M.k-M.θ) * ‖z-w‖^M.θ := by
    refine (hC t L hL z w hz hw).trans ?_
    unfold K
    gcongr
    linarith
  refine ⟨⟨M.θ_pos,by positivity,by positivity,(M.phaseD_cont t).sub continuous_const,
    fun z => (M.phase_real_deriv t z).sub (hasFDerivAt_id (𝕜 := ℝ) z),?_,?_⟩,?_⟩
  · intro z hz
    rw [incD,← M.phaseD_origin t]
    have hx := h0 z 0 hz (by simpa)
    rw [sub_zero] at hx
    refine (hx.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) hz M.θ_pos.le)
      (by positivity))).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add_of_nonneg hL (show 0 ≤ M.k-M.θ from sub_nonneg.mpr (min_le_left _ _)) M.θ_pos.le,
      sub_add_cancel]
  · intro z w hz hw
    rw [incD,incD,sub_sub_sub_cancel_right]
    exact h0 z w hz hw
  intro u hu hf
  obtain ⟨v,hv,hv'⟩ := hB t L hL u hu hf
  refine ⟨v,hv,hv'.mono (mul_le_mul_of_nonneg_right ?_ (hNorm_nonneg _ _ _))⟩
  gcongr
  linarith

end Model
end FLRW
