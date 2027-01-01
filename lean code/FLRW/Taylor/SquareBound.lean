import FLRW.Taylor.Nodal

/-! Calculus for nonnegative majorants of weighted difference squares. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {U V : Space d → ℝ → ℝ} {S A B K : ℝ}

structure SquareBound (S : ℝ) (U : Space d → ℝ → ℝ) (A : ℝ) : Prop where
  nn : 0 ≤ A
  meas : Measurable (Function.uncurry U)
  bound : (∫⁻ x, costIntegral S (U x)) ≤ ENNReal.ofReal A

lemma SquareBound.norm {H : Space d → ℝ → ℂ} (hc : Continuous (Function.uncurry H))
    (ha : 0 ≤ A) (h : energy S H ≤ ENNReal.ofReal A) :
    SquareBound S (fun x t => ‖H x t‖) A :=
  ⟨ha,hc.norm.measurable,h⟩

lemma SquareBound.mono (h : SquareBound S U A) (hb : A ≤ B) : SquareBound S U B :=
  ⟨h.nn.trans hb,h.meas,h.bound.trans (ENNReal.ofReal_le_ofReal hb)⟩

lemma SquareBound.mul (h : SquareBound S U A) (K : ℝ) :
    SquareBound S (fun x t => K * U x t) (K^2 * A) := by
  refine ⟨mul_nonneg (sq_nonneg _) h.nn,measurable_const.mul h.meas,?_⟩
  have he (x : Space d) : costIntegral S (fun t => K * U x t) =
      ENNReal.ofReal (K^2) * costIntegral S (U x) := by
    unfold costIntegral
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _),mul_pow,mul_left_comm]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_right h.bound _

lemma SquareBound.cost_meas (h : SquareBound S U A) :
    Measurable (fun x => costIntegral S (U x)) :=
  Measurable.lintegral_prod_right (f := fun x t => ENNReal.ofReal
    (diffWeight S t * (U x t)^2))
    (((diffWeight_meas _).comp measurable_snd).mul (h.meas.pow_const 2)).ennreal_ofReal

lemma SquareBound.add (h : SquareBound S U A) (g : SquareBound S V B) :
    SquareBound S (fun x t => U x t + V x t) (2*(A+B)) := by
  have hx (x : Space d) : costIntegral S (fun t => U x t + V x t) ≤
      2*(costIntegral S (U x) + costIntegral S (V x)) := by
    have hm : Measurable (U x) := h.meas.comp (measurable_const.prodMk measurable_id)
    unfold costIntegral
    have hm' : Measurable (fun t => ENNReal.ofReal (diffWeight S t * (U x t)^2)) :=
      ((diffWeight_meas S).mul (hm.pow_const 2)).ennreal_ofReal
    rw [← lintegral_add_left hm',
      ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun t => ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (diffWeight_nonneg _ _) (sq_nonneg _))
      (mul_nonneg (diffWeight_nonneg _ _) (sq_nonneg _)),← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    linarith [mul_nonneg (diffWeight_nonneg S t) (sq_nonneg (U x t - V x t))]
  refine ⟨mul_nonneg (by norm_num) (add_nonneg h.nn g.nn),h.meas.add g.meas,
    (lintegral_mono hx).trans ?_⟩
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_left h.cost_meas,
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add h.nn g.nn]
  exact mul_le_mul_right (add_le_add h.bound g.bound) _

lemma SquareBound.energy_le (h : SquareBound S U A) {H : Space d → ℝ → ℂ}
    (he : ∀ᵐ x ∂volume, ∀ t, ‖H x t‖ ≤ U x t) :
    energy S H ≤ ENNReal.ofReal A := by
  refine le_trans (lintegral_mono_ae ?_) h.bound
  filter_upwards [he] with x hx
  exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx t) 2)
      (diffWeight_nonneg _ _))

end FLRW.Taylor
