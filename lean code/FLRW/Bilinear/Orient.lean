import FLRW.Bilinear.Meas

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

/-- The outer integration is in z, so the null set is allowed to depend on the displacement. -/
lemma swap_mass (i : Fin d) {U V : Space d → ℝ → ℝ≥0∞}
    (hu : Measurable (Function.uncurry U))
    (h : ∀ z, ∀ᵐ x ∂volume, V x z ≤ U x z + U (x+z • axis i) (-z)) :
    (∫⁻ z, ∫⁻ x, V x z) ≤ 2 * ∫⁻ x, ∫⁻ z, U x z := by
  let W z := ∫⁻ x, U x z
  have hw : Measurable W := Measurable.lintegral_prod_left (f:=U) hu
  rw [lintegral_lintegral_swap (f:=U) hu.aemeasurable,two_mul]
  change _ ≤ (∫⁻ z, W z) + ∫⁻ z, W z
  have he : (∫⁻ z, W z) + ∫⁻ z, W z = ∫⁻ z, W z + W (-z) := by
    rw [lintegral_add_left hw,(Measure.measurePreserving_neg volume).lintegral_comp hw]
  rw [he]
  apply lintegral_mono
  intro z
  have hm (t : ℝ) : Measurable (fun x => U x t) :=
    hu.comp (measurable_id.prodMk measurable_const)
  refine (lintegral_mono_ae (h z)).trans_eq ?_
  change (∫⁻ x, U x z + U (x+z • axis i) (-z)) = _
  rw [lintegral_add_left (hm z),
    (measurePreserving_add_right volume (z • axis i)).lintegral_comp (hm (-z))]

lemma squared (k a b δ : ℝ) (hδ : 0 ≤ δ) (hb : δ ≤ k*(a+b)) :
    δ^2 ≤ 2*(k*a)^2+2*(k*b)^2 := by
  refine (pow_le_pow_left₀ hδ hb 2).trans ?_
  nlinarith [sq_nonneg (k*a-k*b)]

def diffMass (ρ : ℝ) (i : Fin d) (F : Space d → ℂ) :=
  ∫⁻ z, ∫⁻ x, ENNReal.ofReal (squareStep ρ i F x z)

lemma orient {F : Space d → ℂ} {U : Space d → ℝ → ℝ} (hi : SquareBound ρ U A)
    (h : ∀ z : ℝ, ∀ᵐ x ∂volume, ‖F (x+z • axis i)-F x‖ ≤ U x z + U (x+z • axis i) (-z)) :
    diffMass ρ i F ≤ ENNReal.ofReal (4*A) := by
  let H := fun x z => ENNReal.ofReal (diffWeight ρ z * (U x z)^2)
  have hm : Measurable (Function.uncurry H) :=
    (((diffWeight_meas _).comp measurable_snd).mul (hi.meas.pow_const 2)).ennreal_ofReal
  have ht := swap_mass (U:=fun x z => 2*H x z)
    (V:=fun x z => ENNReal.ofReal (squareStep ρ i F x z)) i ((measurable_const (a:=(2:ℝ≥0∞))).mul hm)
  refine (ht ?_).trans ?_
  · intro z
    filter_upwards [h z] with x hx
    have he := squared 1 (U x z) (U (x+z • axis i) (-z)) ‖F (x+z • axis i)-F x‖ (norm_nonneg _) (by rw [one_mul]; exact hx)
    simp only [one_mul] at he
    have hn := diffWeight_nonneg ρ z
    have hneg : diffWeight ρ (-z) = diffWeight ρ z := by simp only [diffWeight,abs_neg]
    simp only [squareStep,H,hneg]
    have hv := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he hn)
    rw [mul_add,mul_left_comm (diffWeight ρ z) 2,mul_left_comm (diffWeight ρ z) 2,
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hv
    exact hv
  · simp_rw [lintegral_const_mul' _ _ (by finiteness : (2:ℝ≥0∞) ≠ ⊤)]
    change 2*(2*∫⁻ x, costIntegral ρ (U x)) ≤ _
    rw [← mul_assoc,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
      show (4:ℝ≥0∞) = 2*2 by norm_num]
    exact mul_le_mul_right hi.bound _

end FLRW.Bilinear
