import FLRW.Bilinear.Mix

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma linear_min (t : ℝ) : splitPow 1 0 1 t = min 1 t := by
  unfold splitPow
  split
  · next h => rw [min_eq_right h,one_rpow,rpow_one,one_mul]
  · next h => rw [min_eq_left (not_le.mp h).le,rpow_zero]

lemma budget_cost (hr : 0 < ρ) (hu : ρ < 1) (e : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (D : ℝ) :
    costIntegral ρ (budget e A B D) ≤
      ENNReal.ofReal (splitCost ρ 1 0 * charge e ρ A B D) := by
  have he := split_integral hr hu hr zero_le_one (speed_nn ha hb D) (by norm_num)
  simp only [linear_min,one_rpow,one_mul] at he
  have hx : costIntegral ρ (budget e A B D) =
      ENNReal.ofReal (size e A B ^ 2) *
        costIntegral ρ (fun z => min 1 (|z| * speed A B D)) := by
    unfold costIntegral
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _),budget,mul_pow,mul_left_comm]
  rw [hx,charge,mul_left_comm (splitCost _ _ _),ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_right he _

lemma Range.budget_bound (h : Range S ρ e) (hr : 0 < ρ) (hd : LineData i u f g b)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hI : Mass (slopeWeight S (index S e) f g) I)
    (hD : Mass (fun x => (maxAlong i b x)^S) L) :
    SquareBound ρ (majorant e i f g b) (splitCost ρ 1 0 * combined S ρ I L) := by
  have ht : ρ < 1 := by linarith [h.small]
  exact SquareBound.of_mass (majorant_meas e hd) (splitCost_pos ht hr).le
    (density_nn _ _ _ _ _ _) (h.density_mass hd hf hI hD)
    (.of_forall fun x => budget_cost hr ht _ (norm_nonneg _) (norm_nonneg _) _)

end FLRW.Bilinear
