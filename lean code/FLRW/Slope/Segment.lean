import FLRW.Slope.Components

/-! A first-order extrapolation inside a nodal interval forces oscillation of f'. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped Interval
namespace FLRW.Slope
open Hardy
variable {g f : ℝ → ℝ} {a b x y q β : ℝ}

lemma same_sign (hf : Continuous f) (hc : (a,b) ∈ components f)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : |f x| ≤ |f x+f y| := by
  have h0 : (0:ℝ) ∉ [[f x,f y]] := by
    intro h
    obtain ⟨t,ht,he⟩ := intermediate_value_uIcc
      (show ContinuousOn f [[x,y]] from hf.continuousOn) h
    exact hc.2.2.2 t (ordConnected_Ioo.uIcc_subset hx hy ht) he
  rcases lt_or_ge (f x) 0 with hx' | hx'
  · have hy' : f y < 0 := lt_of_not_ge fun h => h0
      ⟨(min_le_left ..).trans hx'.le,h.trans (le_max_right ..)⟩
    rw [abs_of_neg hx',abs_of_neg (add_neg hx' hy')]
    linarith
  have hy' : 0 < f y := lt_of_not_ge fun h => h0
    ⟨(min_le_right ..).trans h,hx'.trans (le_max_left ..)⟩
  rw [abs_of_nonneg hx',abs_of_nonneg (add_nonneg hx' hy'.le)]
  linarith

lemma remainder (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hc : (a,b) ∈ components f) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (he : (y-x)*g x = -2*f x) :
    |y-x| * (|g x|/2) ≤ |∫ t in Ioo (min x y) (max x y), g x-g t| := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi : |∫ t in x..y, g x - g t| = |∫ t in Ioo (min x y) (max x y), g x - g t| := by
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,uIoc, integral_Ioc_eq_integral_Ioo]
  rw [← hi,intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hg.intervalIntegrable x y),
    show -2*f x - (f y-f x) = -(f x + f y) by ring,abs_neg,← mul_div_assoc,← abs_mul,he,
    abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  convert same_sign hf hc hx hy using 1
  ring

lemma jump_segment (hg : Continuous g) (hq : 1 ≤ q) (hβ : 0 ≤ β)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hr : 0 < |y-x|)
    (hJ : IntegrableOn (jump g q β x) (Ioo a b))
    (he : |y-x| * (|g x|/2) ≤ |∫ t in Ioo (min x y) (max x y), g x-g t|) :
    (|g x|/2)^q ≤ |y-x|^β * ∫ t in Ioo a b, jump g q β x t := by
  have hl : max x y - min x y = |y-x| := by rw [max_sub_min_eq_abs,abs_sub_comm]
  have ha := cavg (g := fun t => g x-g t) (continuous_const.sub hg) hq
    (sub_pos.mp (hl.symm ▸ hr : 0 < max x y - min x y))
  rw [hl,abs_mul,abs_of_pos (inv_pos.mpr hr)] at ha
  have hh := rpow_le_rpow (by positivity) ((le_inv_mul_iff₀ hr).mpr he) (zero_le_one.trans hq)
  have hs : Ioo (min x y) (max x y) ⊆ Ioo a b := fun _ ht =>
    ⟨(lt_min hx.1 hy.1).trans ht.1,ht.2.trans (max_lt hx.2 hy.2)⟩
  have hc : ∀ t ∈ Ioo (min x y) (max x y), |x-t| ≤ |y-x| := by
    intro t ht
    rw [← hl,abs_le]
    constructor <;> linarith [min_le_left x y,le_max_left x y,ht.1,ht.2]
  have h := ((mul_le_mul_of_nonneg_left hh hr.le).trans ha).trans
    (jump_integral hg (zero_lt_one.trans_le hq) hβ hr.le hJ hs hc)
  rw [rpow_add hr, rpow_one,mul_assoc] at h
  exact le_of_mul_le_mul_left h hr

end FLRW.Slope
