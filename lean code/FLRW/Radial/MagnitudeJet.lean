import FLRW.Radial.Magnitude

noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
open Taylor
variable {γ : ℝ} {d : ℕ} (M : Model d)

lemma magnitude_cubic (hk : γ ≤ M.k) : ∃ C : ℝ, 0 < C ∧ Cubic γ C 1 M.magnitude := by
  obtain ⟨C,hC,hT⟩ := M.magnitude_smooth.third_bound
  have hc := zero_lt_one.trans_le hC
  refine ⟨C,hc,?_⟩
  intro w h hw hw' hh
  have ha := (hT _ _ (unit_base hw) (normalize_small hw hh)).c0
  rw [osc_dilate hw (by positivity) (M.magnitude_dilate hw),one_mul]
  rw [unit_norm hw h] at ha
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (power_scale hw hw' hk hc.le _)

theorem magnitude_jet (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ M.k) :
    ∃ K : ℝ, Jet γ K 1 M.magnitude M.magnitudeD := by
  obtain ⟨C,_,hc⟩ := M.magnitudeD_hom.holder M.magnitudeD_smooth hg hg' hk M.p_pos.le
    M.magnitudeD_norm
  obtain ⟨D,_,hd⟩ := magnitude_cubic M hk
  refine ⟨_,assemble (B := M.p*2^M.k) (C := C) hg hg' le_rfl M.magnitude_deriv ?_ ?_ ?_ hd⟩
  · intro w hw
    rw [Model.magnitude,Complex.norm_real,Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    exact rpow_le_self_of_le_one (norm_nonneg _) hw M.power.le
  · intro w hw
    rw [mul_one]
    exact (M.magnitudeD_norm w).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (norm_nonneg _) hw M.k_pos.le) M.p_pos.le)
  · intro w v hw hv
    rw [mul_one,one_mul]
    exact hc w v hw hv

end FLRW.Radial
