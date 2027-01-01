import FLRW.Radial.Cubic
import FLRW.Radial.DerivHolder

/-! Constants independent of the rotation parameter. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
open Taylor
variable {γ B C D : ℝ} {d : ℕ} (M : Model d)

def envelope (B C D : ℝ) := max (max 1 B) (max C D)

lemma assemble {Y : ℝ} {F : ℂ → ℂ} {P : ℂ → Der}
    (hg : 0 < γ) (hg' : γ ≤ 1) (hy : 1 ≤ Y)
    (hp : ∀ w, HasFDerivAt F (P w) w)
    (hs : ∀ w, ‖w‖ ≤ 1 → ‖F w‖ ≤ ‖w‖)
    (hb : ∀ w, ‖w‖ ≤ 2 → ‖P w‖ ≤ B * Y)
    (hc : ∀ w v, ‖w‖ ≤ 1 → ‖v-w‖ ≤ 1 → ‖P v-P w‖ ≤ C*Y*(Y*‖v-w‖)^γ)
    (hd : Cubic γ D Y F) :
    Jet γ (envelope B C D) Y F P := by
  have ha : 1 ≤ envelope B C D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB : B ≤ envelope B C D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC : C ≤ envelope B C D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hD : D ≤ envelope B C D := le_trans (le_max_right _ _) (le_max_right _ _)
  have hy0 := zero_lt_one.trans_le hy
  refine ⟨hg,hg',zero_lt_one.trans_le ha,hy,hp,?_,?_,?_,?_⟩
  · exact fun w hw => (hs w hw).trans (le_mul_of_one_le_left (norm_nonneg _) ha)
  · exact fun w hw => (hb w hw).trans (mul_le_mul_of_nonneg_right hB hy0.le)
  · intro w v hw hv
    exact (hc w v hw hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hy0.le) (by positivity))
  intro w h hw hw' hh
  exact (hd w h hw hw' hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD (by positivity)) (by positivity))

theorem power_jet (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ M.k) :
    ∃ K : ℝ, Jet γ K 1 M.polarPower M.powerD := by
  obtain ⟨C,_,hc⟩ := power_holder M hg hg' hk
  obtain ⟨D,_,hd⟩ := power_cubic M hk
  refine ⟨_,assemble (B := M.p*2^M.k) (C := C) hg hg' le_rfl M.polarPower_deriv ?_ ?_ ?_ hd⟩
  · intro w hw
    rw [Model.polarPower,norm_smul,Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (rpow_le_one (norm_nonneg _) hw M.k_pos.le)
  · intro w hw
    rw [mul_one]
    exact (M.powerD_norm w).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (norm_nonneg _) hw M.k_pos.le) M.p_pos.le)
  · simpa only [mul_one,one_mul] using (show ∀ w v, ‖w‖ ≤ 1 → ‖v-w‖ ≤ 1 →
      ‖M.powerD v-M.powerD w‖ ≤ C * ‖v-w‖^γ from hc)

theorem phase_jet (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ M.k) :
    ∃ K : ℝ, ∀ t : ℝ, Jet γ K (amp (-M.κ*t)) (phase M.κ M.k t) (M.phaseD t) := by
  obtain ⟨C,_,hc⟩ := phase_holder M hg hg' hk
  obtain ⟨D,_,hd⟩ := phase_cubic M hk
  refine ⟨envelope (1+M.k*2^M.k) C D,fun t => assemble hg hg' (amp_one _)
    (M.phase_real_deriv t) (fun w _ => (norm_phase _ _ _ _).le) ?_ (hc t) (hd t)⟩
  intro w hw
  have hp := M.k_pos
  refine (M.phaseD_norm t w).trans ?_
  rw [add_mul,one_mul]
  refine add_le_add (amp_one _) ?_
  calc
    _ = M.k * ‖w‖^M.k * |-M.κ*t| := by rw [abs_mul,abs_neg]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (norm_nonneg _) hw hp.le) hp.le) (amp_le _) (abs_nonneg _) (by positivity)

end FLRW.Radial
