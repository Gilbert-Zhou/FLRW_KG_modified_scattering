import FLRW.Radial.WaveCost

noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
open Taylor
variable {A B C k γ : ℝ} {F G : ℂ → ℂ} {w h : ℂ}

lemma osc_eq (F : ℂ → ℂ) (w h : ℂ) :
    osc F w h = inc h (inc h (inc h F)) w := by
  have ha : (2:ℝ) • h = h+h := two_smul _ _
  have hb : (3:ℝ) • h = h+h+h := by
    rw [show (3:ℝ) = 2+1 by norm_num,add_smul,one_smul,ha]
  simp only [osc,stencil,inc,ha,hb,add_assoc]
  ring

lemma inc_dilate (hh : ∀ z, F (A • z) = B • G z) (h z : ℂ) :
    inc (A • h) F (A • z) = B • inc h G z := by
  rw [inc,← smul_add,hh,hh,inc,smul_sub]

lemma osc_dilate (hp : 0 < A) (hb : 0 ≤ B) (hh : ∀ z, F (A • z) = B • G z)
    (w h : ℂ) :
    ‖osc F w h‖ = B * ‖inc (unitAt A h)
      (inc (unitAt A h) (inc (unitAt A h) G)) (unitAt A w)‖ := by
  let u := unitAt A h
  have he := inc_dilate (inc_dilate (inc_dilate hh u) u) u (unitAt A w)
  unfold u at he
  rw [unit_cancel hp,unit_cancel hp] at he
  rw [osc_eq,he,norm_smul,Real.norm_of_nonneg hb]

lemma normalize_small (hw : 0 < ‖w‖) (hh : 6 * ‖h‖ ≤ ‖w‖) :
    6 * ‖unitAt ‖w‖ h‖ ≤ 1 := by
  rw [unit_norm hw,← mul_div_assoc,div_le_iff₀ hw,one_mul]
  exact hh

lemma power_scale (ha : 0 < A) (ha' : A ≤ 1) (hk : γ ≤ k) (hc : 0 ≤ C) (h : ℂ) :
    A * A^k * (C * (‖h‖/A)^3) ≤ C * A^(γ-2) * ‖h‖^3 := by
  have he : A^(γ-2) = A^γ/A^2 := by rw [rpow_sub ha,rpow_two]
  rw [he]
  calc
    _ ≤ A * A^γ * (C * (‖h‖/A)^3) := by
      have he' := rpow_le_rpow_of_exponent_ge ha ha' hk
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' ha.le) (by positivity)
    _ = _ := by field_simp

lemma rotate_scale (k L : ℝ) (ha : 0 < A) (z : ℂ) :
    rotate k L (A • z) = A • rotate k (L*A^k) z := by
  simp only [rotate,wave,norm_smul,Real.norm_of_nonneg ha.le,
    mul_rpow ha.le (norm_nonneg z),smul_mul_assoc,mul_assoc]

end FLRW.Radial
