import FLRW.Radial.Weighted

noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
variable {γ : ℝ} {d : ℕ} (M : Model d)

lemma coeff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (x : E) :
    a • x - b • x = (a-b) • x := (sub_smul a b x).symm

lemma twist_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a b c : ℂ) (x y z : E) :
    a • (x + c • y) - b • (x + c • z) =
      (a-b) • x + a • c • (y-z) + (a-b) • c • z := by
  simp only [smul_add,sub_smul,smul_sub]
  abel

lemma power_holder (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ M.k) :
    ∃ K : ℝ, 0 < K ∧ LocalHolder γ K M.powerD := by
  obtain ⟨B,hB,hb⟩ := radius_holder hg hg' hk
  obtain ⟨C,hC,hc⟩ := shear_holder M hg hg' hk
  refine ⟨B+C,by linarith,?_⟩
  intro w v hw hd
  rw [Model.powerD,Model.powerD,add_sub_add_comm,coeff_sub (‖v‖^M.k) (‖w‖^M.k) (ContinuousLinearMap.id ℝ ℂ)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,add_mul]
  exact add_le_add (hb w v hw hd) (hc w v hw hd)

def twisted (M : Model d) (L : ℝ) (z : ℂ) : Taylor.Der :=
  wave L (fun z => ‖z‖^M.k) z •
    (ContinuousLinearMap.id ℝ ℂ + (↑L * Complex.I) • M.shear z)

lemma twisted_diff (L : ℝ) (w v : ℂ) :
    ‖twisted M L v - twisted M L w‖ ≤
      ‖wave L (fun z => ‖z‖^M.k) v - wave L (fun z => ‖z‖^M.k) w‖ +
      |L| * ‖M.shear v - M.shear w‖ +
      ‖wave L (fun z => ‖z‖^M.k) v - wave L (fun z => ‖z‖^M.k) w‖ * (|L| * (M.k * ‖w‖^M.k)) := by
  let P := wave L (fun z => ‖z‖^M.k)
  let c := (↑L * Complex.I)
  have he : twisted M L v - twisted M L w =
      (P v-P w) • ContinuousLinearMap.id ℝ ℂ + P v • c • (M.shear v-M.shear w)
      + (P v-P w) • c • M.shear w := twist_sub (P v) (P w) c _ _ _
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · simp only [norm_smul,ContinuousLinearMap.norm_id,P,wave_norm,c,norm_mul,Complex.norm_I,
      mul_one,one_mul,Complex.norm_real,Real.norm_eq_abs,le_refl]
  · simp only [norm_smul,c,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (M.shear_norm w) (abs_nonneg _))
      (norm_nonneg _)

lemma phase_holder (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ M.k) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, ∀ w v : ℂ, ‖w‖ ≤ 1 → ‖v-w‖ ≤ 1 →
      ‖M.phaseD t v - M.phaseD t w‖ ≤ K * amp (-M.κ*t) * (amp (-M.κ*t)*‖v-w‖)^γ := by
  obtain ⟨B,hB,hb⟩ := radius_holder hg hg' hk
  obtain ⟨C,hC,hc⟩ := shear_holder M hg hg' hk
  obtain ⟨D,hD,hd⟩ := weighted_wave hg hg' hk
  have hkp := M.k_pos
  have hbp := zero_lt_one.trans_le hB
  have hcp := zero_lt_one.trans_le hC
  refine ⟨B+C+D*M.k,by positivity,?_⟩
  intro t w v hw hv
  let L := -M.κ*t
  let Y := amp L
  let P := wave L (fun z => ‖z‖^M.k)
  have hp := amp_pos L
  have hu : ‖v-w‖^γ ≤ (Y*‖v-w‖)^γ :=
    rpow_le_rpow (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (amp_one L)) hg.le
  have h1 : ‖P v-P w‖ ≤ Y * (B * (Y*‖v-w‖)^γ) :=
    (wave_diff L _ w v).trans (mul_le_mul (amp_le _) ((hb w v hw hv).trans
      (mul_le_mul_of_nonneg_left hu hbp.le)) (norm_nonneg _) hp.le)
  have h2 := mul_le_mul (amp_le L) ((hc w v hw hv).trans
    (mul_le_mul_of_nonneg_left hu hcp.le)) (norm_nonneg _) hp.le
  have h3 : ‖P v-P w‖ * (|L| * (M.k * ‖w‖^M.k)) ≤
      (Y * M.k) * (D * (Y*‖v-w‖)^γ) := by
    rw [show ‖P v-P w‖ * (|L| * (M.k * ‖w‖^M.k)) =
      (|L| * M.k) * (‖P v-P w‖ * ‖w‖^M.k) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (amp_le L) hkp.le)
      (hd L w v hw hv) (by positivity) (mul_nonneg hp.le hkp.le)
  exact (twisted_diff M L w v).trans ((add_le_add (add_le_add h1 h2) h3).trans_eq
    (by unfold Y L; ring))

end FLRW.Radial
