import FLRW.Radial.Normalize

/-! Hölder estimates including the zero set by separating a small annulus
from points at distance comparable to the radius. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E}
  {k γ B : ℝ}

def LocalHolder (γ C : ℝ) (F : ℂ → E) : Prop :=
  ∀ w v : ℂ, ‖w‖ ≤ 1 → ‖v-w‖ ≤ 1 → ‖F v-F w‖ ≤ C * ‖v-w‖^γ

lemma Homogeneous.holder (hh : Homogeneous k F) (hs : SmoothAway F)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ k) (hb : 0 ≤ B)
    (hF : ∀ z, ‖F z‖ ≤ B * ‖z‖^k) : ∃ C : ℝ, 1 ≤ C ∧ LocalHolder γ C F := by
  obtain ⟨C,hC,hl⟩ := hh.annular hs
  have hp := hg.le.trans hk
  refine ⟨max C (2*B*3^k),hC.trans (le_max_left _ _),?_⟩
  intro w v hw hd
  rcases le_or_gt ‖w‖ (2*‖v-w‖) with h | h
  · have hv : ‖v‖ ≤ 3*‖v-w‖ := by linarith [(abs_le.mp (abs_norm_sub_norm_le v w)).2]
    have hn : ‖w‖ ≤ 3*‖v-w‖ := by linarith [norm_nonneg (v-w)]
    have ha := rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hd hg.le hk
    refine (norm_sub_le _ _).trans ((add_le_add (hF _) (hF _)).trans ?_)
    calc
      _ ≤ B * (3*‖v-w‖)^k + B * (3*‖v-w‖)^k := by gcongr
      _ = 2*B*3^k * ‖v-w‖^k := by rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3) (norm_nonneg _)]; ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) ha (by positivity)
        (le_trans (by positivity : 0 ≤ 2*B*3^k) (le_max_right _ _))
  have hw0 : 0 < ‖w‖ := by linarith [norm_nonneg (v-w)]
  have h' := hl w v hw0 (by linarith)
  have hr : ‖v-w‖/‖w‖ ≤ 1 := (div_le_iff₀ hw0).mpr (by linarith)
  have ht := self_le_rpow_of_le_one (by positivity) hr hg'
  have hC0 := zero_lt_one.trans_le hC
  calc
    _ ≤ C * ‖w‖^γ * (‖v-w‖/‖w‖)^γ := h'.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hw0 hw hk) hC0.le)
        ht (by positivity) (by positivity))
    _ = C * ‖v-w‖^γ := by
      rw [mul_assoc,← mul_rpow hw0.le (by positivity),mul_div_cancel₀ _ hw0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma radius_holder (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ LocalHolder γ C (fun z : ℂ => ‖z‖^k) :=
  (radius_hom k).holder (norm_pow_smooth k) hg hg' hk (B := 1) zero_le_one
    (by intro z; rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _),one_mul])

lemma shear_holder {d : ℕ} (M : Model d) (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ M.k) :
    ∃ C : ℝ, 1 ≤ C ∧ LocalHolder γ C M.shear :=
  (shear_hom M).holder (shear_smooth M) hg hg' hk M.k_pos.le M.shear_norm

end FLRW.Radial
