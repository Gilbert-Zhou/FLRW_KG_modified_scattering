import FLRW.Line.Strong

/-! Real-valued maximal averages. The estimate for all radii is asserted
only where the extended maximal function is finite. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {q : ℝ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {f : Space d → E}

def maxAlong (i : Fin d) (f : Space d → E) (x : Space d) :=
  (dirMax i (fun z => ENNReal.ofReal ‖f z‖) x).toReal

theorem maxAlong_meas (i : Fin d) (hf : Measurable f) : Measurable (maxAlong i f) :=
  (dirMax_meas i hf.norm.ennreal_ofReal).ennreal_toReal

omit [MeasurableSpace E] [BorelSpace E] in
theorem maxAlong_nonneg (i : Fin d) (f : Space d → E) (x : Space d) :
    0 ≤ maxAlong i f x := ENNReal.toReal_nonneg

theorem maxAlong_strong (i : Fin d) (hf : Measurable f) (hq : 1 < q)
    (hi : Integrable (fun x => ‖f x‖^q)) :
    (∀ᵐ x ∂volume, dirMax i (fun z => ENNReal.ofReal ‖f z‖) x < ⊤) ∧
    Integrable (fun x => maxAlong i f x ^ q) ∧
    (∫ x, maxAlong i f x ^ q) ≤ maxCost q * ∫ x, ‖f x‖ ^ q := by
  have hp := zero_lt_one.trans hq
  let F := fun z => ENNReal.ofReal ‖f z‖
  have hm : Measurable F := hf.norm.ennreal_ofReal
  have he : (∫⁻ x, F x ^ q) = ENNReal.ofReal (∫ x, ‖f x‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun _ => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le
  have hs := dirMax_strong i hm hq
  rw [he,← ENNReal.ofReal_mul (maxCost_pos hq).le] at hs
  have hfin := (hs.trans_lt ENNReal.ofReal_lt_top).ne
  have hm' := (dirMax_meas i hm).pow_const q
  have ha := ae_lt_top hm' hfin
  refine ⟨?_,?_,?_⟩
  · filter_upwards [ha] with x hx
    change dirMax i F x < ⊤
    apply lt_top_iff_ne_top.mpr
    intro h
    rw [h,ENNReal.top_rpow_of_pos hp] at hx
    exact lt_irrefl _ hx
  · simp_rw [maxAlong,ENNReal.toReal_rpow]
    exact integrable_toReal_of_lintegral_ne_top hm'.aemeasurable hfin
  have h0 : 0 ≤ ∫ x, ‖f x‖^q := integral_nonneg fun x => rpow_nonneg (norm_nonneg _) _
  simp_rw [maxAlong,ENNReal.toReal_rpow]
  change (∫ x, (dirMax i F x ^ q).toReal) ≤ _
  rw [integral_toReal hm'.aemeasurable ha]
  exact (ENNReal.le_ofReal_iff_toReal_le hfin (mul_nonneg (maxCost_pos hq).le h0)).mp hs

omit [MeasurableSpace E] [BorelSpace E] in
theorem maxAlong_ball (i : Fin d) {x : Space d} {r : ℝ}
    (hx : dirMax i (fun z => ENNReal.ofReal ‖f z‖) x < ⊤) (hr : 0 < r)
    (hi : IntegrableOn (fun z : ℝ => ‖f (x + z • axis i)‖) (ball 0 r)) :
    (∫ z in ball (0:ℝ) r, ‖f (x + z • axis i)‖) ≤ 2*r * maxAlong i f x := by
  have h := lintegral_ball_le_centeredMaximal (fun z => ENNReal.ofReal ‖f (x+z • axis i)‖) 0 hr
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z => norm_nonneg _)] at h
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx.ne) h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at he
  exact he

end FLRW
