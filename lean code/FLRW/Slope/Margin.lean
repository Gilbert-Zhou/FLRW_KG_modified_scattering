import FLRW.Slope.Fraction

/-! Parameters for the second slope bound. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {g : Space d → ℂ} {u : CField d} {τ β q s S b X : ℝ}

def margin (d : ℕ) (b q β : ℝ) := (β/q + min 1 (b-1-dimensionLoss d q))/2

def spaceOrder (d : ℕ) (b q β : ℝ) := b-1-margin d b q β

lemma threshold (hq : 2 < q) (he : q+β = 2*S)
    (hl : (d:ℝ)/2+(S-(d:ℝ)/2)/(q/2) < b) :
    1+β/q+dimensionLoss d q < b := by
  have hp : 0 < q := by linarith
  convert hl using 1
  unfold dimensionLoss
  field_simp
  linarith

lemma margin_spec (hq : 2 < q) (hb : 0 ≤ β) (hb' : β < 1)
    (hl : 1+β/q+dimensionLoss d q < b) :
    0 < margin d b q β ∧ margin d b q β < 1 ∧ β < margin d b q β * q ∧
      dimensionLoss d q < spaceOrder d b q β := by
  have hp : 0 < q := by linarith
  have ht : β/q < min 1 (b-1-dimensionLoss d q) :=
    lt_min ((div_lt_iff₀ hp).mpr (by linarith)) (by linarith)
  have hn := div_nonneg hb hp.le
  have ha := min_le_left 1 (b-1-dimensionLoss d q)
  have he := min_le_right 1 (b-1-dimensionLoss d q)
  unfold spaceOrder margin
  rw [← div_lt_iff₀ hp]
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

lemma lower_total (i : Fin d) (hg : Rep u g) (hu : HBound (s+τ) 0 u X)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hq : 2 ≤ q) (hs : dimensionLoss d q < s)
    (hb : 0 < β) (hp : β < τ*q) :
    totalVar i g q β ≤
      ENNReal.ofReal (((2*sobolevFactor d s q)^q * capCost (τ*q) β) * X^q) := by
  have hx := (hNorm_nonneg _ _ _).trans hu.2
  have hc := sobolevFactor_nonneg hs
  have hm : Measurable (Function.uncurry (fun x z =>
      ENNReal.ofReal (variation i g q β x z))) :=
    (variation_meas i hg.1.measurable q β).ennreal_ofReal
  let K := 2*sobolevFactor d s q * X
  have hk : 0 ≤ K := by unfold K; positivity
  have h z := fixed_step hg (by linarith : 0 < q) hk z (step_qBound i z hu ht ht' hq hs) β
  unfold totalVar
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (fraction_integral ht hb hp) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (rpow_nonneg hk _)]
  unfold K
  rw [mul_rpow (by positivity) hx]
  congr 1
  ring

end FLRW.Slope
