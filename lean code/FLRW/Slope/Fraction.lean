import FLRW.Slope.Translate

/-! The strict embedding margin gives a summable scalar kernel. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {i : Fin d} {g : Space d → ℂ} {u : CField d} {τ β q C : ℝ}

def fraction (τ β q t : ℝ) := (min 1 (t^τ))^q / t^(1+β)

lemma fraction_integral (ht : 0 < τ) (hb : 0 < β) (hp : β < τ*q) :
    (∫⁻ z, ENNReal.ofReal (fraction τ β q |z|)) ≤ ENNReal.ofReal (capCost (τ*q) β) := by
  have hm : Measurable (fraction τ β q) := by unfold fraction; fun_prop
  have h1 : ∀ t > 0, t ≤ 1 → fraction τ β q t ≤ 1 * t^(τ*q-β-1) := by
    intro t h he
    rw [fraction,min_eq_right (rpow_le_one h.le he ht.le),← rpow_mul h.le,one_mul,
      show τ*q-β-1=τ*q-(1+β) by ring,rpow_sub h]
  have h2 : ∀ t > 1, fraction τ β q t ≤ 1 * t^(-β-1) := by
    intro t h
    rw [fraction,min_eq_left (one_le_rpow h.le ht.le),one_rpow,
      show -β-1=-(1+β) by ring,rpow_neg (zero_le_one.trans h.le),div_eq_mul_inv]
  simpa only [one_mul,one_rpow,one_div,capCost] using split_power hm
    zero_lt_one (sub_pos.mpr hp) hb zero_le_one zero_le_one h1 h2

lemma fixed_step (hg : Rep u g) (hq : 0 < q) (hc : 0 ≤ C) (z : ℝ)
    (h : QBound q (stepDiff i u z) (C * min 1 (|z|^τ))) (β : ℝ) :
    (∫⁻ x, ENNReal.ofReal (variation i g q β x z)) ≤
      ENNReal.ofReal (C^q) * ENNReal.ofReal (fraction τ β q |z|) := by
  have he : (fun x => variation i g q β x z) =ᵐ[volume]
      (fun x => ‖stepDiff i u z x‖^q / |z|^(1+β)) := by
    filter_upwards [hg.stepDiff i z] with x hx
    simp only [variation,hx]
  obtain ⟨hi,hj⟩ := h.integral hq
  have hi' : Integrable (fun x => variation i g q β x z) :=
    (hi.div_const _).congr he.symm
  have hh : 0 ≤ min 1 (|z|^τ) := le_min zero_le_one (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (.of_forall fun x => variation_nn _ _ _ _ _ _),integral_congr_ae he,integral_div,
    ← ENNReal.ofReal_mul (rpow_nonneg hc _),fraction,← mul_div_assoc,← mul_rpow hc hh]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hj (by positivity))

end FLRW.Slope
