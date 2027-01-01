import FLRW.Hardy.Combine

/-! Absorb the rescaled copy using the strict condition β < 1. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Hardy
variable {g : ℝ → ℝ} {a b q β K : ℝ}

lemma dilation_exists (q β : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ (β < 1 → 2^q * K^(β-1) ≤ 1/2) := by
  by_cases hb : β < 1
  · have ht : Tendsto (fun t : ℝ => 2^q * t^(β-1)) atTop (𝓝 0) := by
      simpa only [neg_neg, mul_zero] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(β-1))).const_mul ((2:ℝ)^q)
    obtain ⟨K,hK,hc⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
    exact ⟨K,hK,fun _ => hc.le⟩
  exact ⟨1,le_rfl,fun h => (hb h).elim⟩

def dilation (q β : ℝ) := (dilation_exists q β).choose

def leftCost (q β : ℝ) := 2 * cost q β (dilation q β) / dilation q β

lemma leftCost_pos (q β : ℝ) : 0 < leftCost q β := by
  have hk := zero_lt_one.trans_le (dilation_exists q β).choose_spec.1
  exact div_pos (mul_pos zero_lt_two (cost_pos q β hk)) hk

lemma left_bound (hg : Continuous g) (hq : 1 ≤ q) (hβ : 0 ≤ β) (hb : β < 1)
    (hab : a < b) (hm : (∫ y in Ioo a b, g y) = 0)
    (hJ : Integrable (Function.uncurry (jump g q β))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))) :
    (∫ x in Ioo a b, weight g q β a x) ≤
      leftCost q β * (∫ x in Ioo a b, ∫ y in Ioo a b, jump g q β x y) := by
  let K := dilation q β
  have hK : 1 ≤ K := (dilation_exists q β).choose_spec.1
  have hk := zero_lt_one.trans_le hK
  have h1 : 2^q * K^(β-1) ≤ 1/2 := (dilation_exists q β).choose_spec.2 hb
  have ha := combined hg hq hβ hb hK hab hm hJ
  have hw : 0 ≤ ∫ x, left g q β a b x := integral_nonneg (left_nn g q β a b)
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hk.le hw)
  unfold left at ha h2
  rw [integral_indicator measurableSet_Ioo] at ha h2
  unfold leftCost
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  change _ ≤ 2 * cost q β K * _
  linarith only [ha,h2]

end FLRW.Hardy
