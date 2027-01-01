import FLRW.Slope.Point

/-! The slope integral on a bounded component. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ENNReal
namespace FLRW.Slope
open Hardy
variable {g f : ℝ → ℝ} {a b q β : ℝ}

def lineCost (q β : ℝ) := 2^β * hardyCost q β + 2^(q+β)

lemma lineCost_pos (q β : ℝ) : 0 < lineCost q β := by
  have := hardyCost_pos q β
  unfold lineCost
  positivity

lemma on_interval (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hq : 1 ≤ q) (hβ : 0 ≤ β) (hb : β < 1) (hc : (a,b) ∈ components f) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (density q β |f x| |g x|)) ≤
      ENNReal.ofReal (lineCost q β) * energy g q β a b := by
  by_cases he : energy g q β a b < ⊤
  case neg =>
    rw [not_lt_top_iff.mp he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lineCost_pos q β)).ne']
    exact le_top
  have hi := (energy_iff hg.measurable).mp he
  have h := hardyMeanZero hg hq hβ hb hc.1 (mean hd hg hc)
  let F x := ENNReal.ofReal (|g x|^q * boundary a b x ^ (-β))
  let G x := ∫⁻ y in Ioo a b, ENNReal.ofReal (jump g q β x y)
  let A := ENNReal.ofReal (2^β)
  let B := ENNReal.ofReal (2^(q+β))
  have hm : Measurable (fun x => A * F x) := by
    unfold F boundary
    fun_prop
  have hp : (∫⁻ x in Ioo a b, ENNReal.ofReal (density q β |f x| |g x|)) ≤
      ∫⁻ x in Ioo a b, A * F x + B * G x := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hi.prod_right_ae] with x hx hj
    have hJ : IntegrableOn (jump g q β x) (Ioo a b) := hj
    have hs := ENNReal.ofReal_le_ofReal (point hd hg hq hβ hc hx hJ)
    have _ := boundary_pos hx
    have _ : 0 ≤ ∫ y in Ioo a b, jump g q β x y := integral_nonneg (jump_nn g q β x)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^(q+β)),
      ofReal_integral_eq_lintegral_ofReal hJ (.of_forall (jump_nn g q β x))] at hs
    exact hs
  rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hp
  have hC := hardyCost_pos q β
  rw [lineCost, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), add_mul, mul_assoc]
  exact hp.trans (add_le_add (mul_le_mul_right h A) le_rfl)

end FLRW.Slope
