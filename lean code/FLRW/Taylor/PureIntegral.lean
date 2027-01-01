import FLRW.Taylor.SquareBound

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {U : Space d → ℝ → ℝ} {F : Space d → ℝ} {S C A Y γ : ℝ}
  {i : Fin d} {u : CField d} {f g b : Space d → ℂ}

lemma SquareBound.of_mass (hm : Measurable (Function.uncurry U)) (hC : 0 ≤ C)
    (hn : ∀ x, 0 ≤ F x) (hf : Mass F A)
    (h : ∀ᵐ x ∂volume, costIntegral S (U x) ≤ ENNReal.ofReal (C*F x)) :
    SquareBound S U (C*A) := by
  refine ⟨mul_nonneg hC ((integral_nonneg hn).trans hf.2),hm,(lintegral_mono_ae h).trans ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.1.const_mul C)
    (.of_forall fun x => mul_nonneg hC (hn x)),integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hf.2 hC)

lemma pure_meas (γ Y : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (Function.uncurry (pure γ Y f g)) := by
  unfold Function.uncurry pure splitPow
  apply Measurable.ite
  · apply measurableSet_le <;> fun_prop
  all_goals fun_prop

lemma pure_bound (hd : LineData i u f g b) (hy : 0 < Y)
    (hs : 0 < S) (ht : S < 3) (hb : 1+γ < S)
    (h : Mass (slopeWeight S (2*(S-(1+γ))) f g) A) :
    SquareBound S (pure γ Y f g) (splitCost S 3 (1+γ) * (6*Y)^(2*S) * A) := by
  have hc := splitCost_pos ht hb
  refine SquareBound.of_mass (pure_meas _ _ hd.rep.1.measurable hd.cg.measurable)
    (by positivity) (slopeWeight_nn _ _ _ _) h ?_
  filter_upwards [hd.nodal] with x hx
  have hz : ‖f x‖ = 0 → 6*Y*‖g x‖ = 0 := by
    intro he
    rw [hx (norm_eq_zero.mp he),norm_zero,mul_zero]
  refine (split_integral hs ht hb (norm_nonneg _) (by positivity) hz).trans_eq ?_
  rw [slopeWeight,mul_rpow (by positivity : 0 ≤ 6*Y) (norm_nonneg _),
    show 2*(1+γ-S)=-(2*(S-(1+γ))) by ring]
  congr 1
  ring

end FLRW.Taylor
