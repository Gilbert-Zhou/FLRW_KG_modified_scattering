import FLRW.Radial.Dilate

noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
open Taylor
variable {d : ℕ} (M : Model d) {γ A : ℝ}

def Cubic (γ C Y : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ w h : ℂ, 0 < ‖w‖ → ‖w‖ ≤ 1 → 6 * ‖h‖ ≤ ‖w‖ →
    ‖osc F w h‖ ≤ C * ‖w‖^(γ-2) * (Y*‖h‖)^3

lemma power_dilate (ha : 0 < A) (z : ℂ) :
    M.polarPower (A • z) = (A * A^M.k) • M.polarPower z := by
  rw [Model.polarPower,Model.polarPower,norm_smul,Real.norm_of_nonneg ha.le,
    mul_rpow ha.le (norm_nonneg _),smul_smul,smul_smul]
  congr 1
  ring

lemma power_cubic (hk : γ ≤ M.k) : ∃ C : ℝ, 0 < C ∧ Cubic γ C 1 M.polarPower := by
  have hs : SmoothAway M.polarPower := fun z hz =>
    (norm_pow_smooth _ _ hz).smul contDiffAt_id
  obtain ⟨C,hC,hT⟩ := hs.third_bound
  have hc := zero_lt_one.trans_le hC
  refine ⟨C,hc,?_⟩
  intro w h hw hw' hh
  have ha := (hT _ _ (unit_base hw) (normalize_small hw hh)).c0
  rw [osc_dilate hw (by positivity) (power_dilate M hw),one_mul]
  rw [unit_norm hw h] at ha
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (power_scale hw hw' hk hc.le _)

lemma phase_cubic (hk : γ ≤ M.k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, Cubic γ C (amp (-M.κ*t)) (phase M.κ M.k t) := by
  obtain ⟨C,hC,hT⟩ := rotate_bound M.k
  refine ⟨C,hC,?_⟩
  intro t w h hw hw' hh
  let L := -M.κ*t
  have hp := amp_pos L
  have hL : |L*‖w‖^M.k| ≤ amp L := by
    rw [abs_mul,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (rpow_le_one hw.le hw' M.k_pos.le)).trans
      (amp_le _)
  have ha := hT _ _ (amp_one L) hL _ _ (unit_base hw) (normalize_small hw hh)
  rw [unit_norm hw h,abs_mul,abs_of_nonneg (rpow_nonneg hw.le _)] at ha
  change ‖osc (rotate M.k L) w h‖ ≤ C * ‖w‖^(γ-2) * (amp L*‖h‖)^3
  rw [osc_dilate hw hw.le (rotate_scale M.k L hw)]
  refine (mul_le_mul_of_nonneg_left ha hw.le).trans ?_
  calc
    _ = (‖w‖ * ‖w‖^M.k * (C * (‖h‖/‖w‖)^3)) * (|L| * amp L ^ 2) := by ring
    _ ≤ (C * ‖w‖^(γ-2) * ‖h‖^3) * (amp L * amp L^2) := mul_le_mul
      (power_scale hw hw' hk hC.le _) (mul_le_mul_of_nonneg_right (amp_le L) (sq_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by ring

end FLRW.Radial
