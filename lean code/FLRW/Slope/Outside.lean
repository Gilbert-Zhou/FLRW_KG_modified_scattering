import FLRW.Slope.Powers

/-! Two radial majorants, with the radius determined by the data. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {R α β q D E B M : ℝ} {F : ℝ → ℝ}

lemma split_power (hm : Measurable F) (hr : 0 < R) (ha : 0 < α)
    (hb : 0 < β) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : ∀ t > 0, t ≤ R → F t ≤ D * t^(α-1)) (h' : ∀ t > R, F t ≤ E * t^(-β-1)) :
    (∫⁻ z, ENNReal.ofReal (F |z|)) ≤
      ENNReal.ofReal (2 * (D * (R^α / α) + E * (R^(-β) / β))) := by
  have h1 := add_le_add (integrate_small hr ha hd h) (integrate_large hr hb he h')
  have h2 := lintegral_union_le (μ := volume) (fun t => ENNReal.ofReal (F t)) (Ioc 0 R) (Ioi R)
  rw [Ioc_union_Ioi_eq_Ioi hr.le] at h2
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (integrate_even hm).trans (mul_le_mul_right (h2.trans h1) _)

def outside (q β M B t : ℝ) := if M < t*B then B^q / t^(1+β) else 0

lemma outside_nn (q β M : ℝ) (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ outside q β M B t := by unfold outside; split <;> positivity

lemma outside_integral (hM : 0 < M) (hB : 0 ≤ B) (hb : 0 < β) (hq : 0 < q) :
    (∫⁻ z, ENNReal.ofReal (outside q β M B |z|)) ≤
      ENNReal.ofReal (2/β * M^(-β) * B^(q+β)) := by
  rcases hB.eq_or_lt with he | hp
  · simp [← he,outside,not_lt_of_ge hM.le]
  have hm : Measurable (outside q β M B) := by
    unfold outside
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_id.mul measurable_const))
      (by fun_prop) measurable_const
  have h : ∀ t > 0, t ≤ M/B → outside q β M B t ≤ 0 * t^((1:ℝ)-1) := by
    intro t _ ht
    simp only [outside,if_neg (not_lt.mpr ((le_div_iff₀ hp).mp ht)),zero_mul,le_refl]
  have h' : ∀ t > M/B, outside q β M B t ≤ B^q * t^(-β-1) := by
    intro t ht
    have ht' := (div_pos hM hp).trans ht
    rw [outside,if_pos ((div_lt_iff₀ hp).mp ht),show -β-1=-(1+β) by ring,
      rpow_neg ht'.le,div_eq_mul_inv]
  refine (split_power hm (div_pos hM hp) zero_lt_one hb le_rfl (by positivity) h h').trans_eq ?_
  rw [zero_mul,zero_add, div_rpow hM.le hp.le,rpow_neg hp.le, rpow_add hp]
  congr 1
  field_simp

end FLRW.Slope
