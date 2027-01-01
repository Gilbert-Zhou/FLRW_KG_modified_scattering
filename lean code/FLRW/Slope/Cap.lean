import FLRW.Slope.Outside

/-! Integral of the minimum of the two linear increment bounds. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {q β A B : ℝ}

def cap (q β A B t : ℝ) := (min A (t*B))^q / t^(1+β)

lemma cap_nn (q β : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cap q β A B t := div_nonneg (rpow_nonneg (le_min hA (by positivity)) _) (by positivity)

def capCost (q β : ℝ) := 2 * ((q-β)⁻¹ + β⁻¹)

lemma capCost_pos (hb : 0 < β) (hq : β < q) : 0 < capCost q β := by
  have := sub_pos.mpr hq
  unfold capCost
  positivity

lemma cap_integral (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 < β) (hq : β < q) :
    (∫⁻ z, ENNReal.ofReal (cap q β A B |z|)) ≤
      ENNReal.ofReal (capCost q β * (A^(q-β) * B^β)) := by
  have hp := hb.trans hq
  rcases hA.eq_or_lt with he | ha
  · have hz (z : ℝ) : min (0:ℝ) (|z| * B) = 0 := min_eq_left (by positivity)
    simp [cap,← he,hz,zero_rpow hp.ne']
  rcases hB.eq_or_lt with he | hB'
  · simp [cap,← he,min_eq_right hA,zero_rpow hp.ne']
  have hm : Measurable (cap q β A B) := by unfold cap; fun_prop
  have h : ∀ t > 0, t ≤ A/B → cap q β A B t ≤ B^q * t^(q-β-1) := by
    intro t ht hc
    rw [cap,min_eq_right ((le_div_iff₀ hB').mp hc),mul_rpow ht.le hB,
      show q-β-1 = q-(1+β) by ring, rpow_sub ht]
    exact le_of_eq (by ring)
  have h' : ∀ t > A/B, cap q β A B t ≤ A^q * t^(-β-1) := by
    intro t ht
    have ht' := (div_pos ha hB').trans ht
    rw [cap,min_eq_left ((div_lt_iff₀ hB').mp ht).le,
      show -β-1=-(1+β) by ring,rpow_neg ht'.le,div_eq_mul_inv]
  refine (split_power hm (div_pos ha hB') (sub_pos.mpr hq) hb (by positivity)
    (by positivity) h h').trans_eq ?_
  rw [capCost,div_rpow hA hB,div_rpow hA hB,rpow_neg hA,rpow_neg hB,rpow_sub ha,
    rpow_sub hB']
  congr 1
  have := sub_pos.mpr hq
  field_simp
  <;> ring

end FLRW.Slope
