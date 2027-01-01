import FLRW.Slope.RealLine
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.Separable

/-! On the real zero set only isolated points can carry a nonzero derivative. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ENNReal
namespace FLRW.Slope
open Hardy
variable {g f : ℝ → ℝ} {q β : ℝ}

lemma derivative_on_zeros (hd : ∀ t, HasDerivAt f (g t) t) :
    ∀ᵐ t ∂volume, f t = 0 → g t = 0 := by
  let Z : Set ℝ := {t | f t = 0}
  have hc := countable_ofPred_isolated_within (s := Z)
  filter_upwards [compl_mem_ae_iff.mpr (hc.measure_zero (volume : Measure ℝ))] with x hx
  intro h
  by_contra h'
  have he : ∀ᶠ y in 𝓝[Z \ {x}] x, f y ≠ 0 :=
    ((hd x).eventually_ne (c := 0) h').filter_mono
      (nhdsWithin_mono x (show Z \ {x} ⊆ ({x} : Set ℝ)ᶜ from fun _ hh => hh.2))
  apply hx
  refine ⟨h,?_⟩
  apply eventually_false_iff_eq_bot.mp
  exact (he.and self_mem_nhdsWithin).mono (fun y hy => hy.1 hy.2.1)

lemma compare_component {u v U : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≤ U)
    (hz : u = 0 → v = 0) (hq : 1 ≤ q) (hβ : 0 ≤ β) :
    U^(-β) * v^(q+β) ≤ density q β u v := by
  rcases eq_or_lt_of_le hu with h0 | h0
  · have hp := zero_lt_one.trans_le hq
    rw [density,hz h0.symm,zero_rpow (by positivity : q+β ≠ 0),mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos h0 h (neg_nonpos.mpr hβ))
    (by positivity)

lemma component_bound {u v : ℂ}
    (hr : u.re = 0 → v.re = 0) (hi : u.im = 0 → v.im = 0)
    (hq : 1 ≤ q) (hβ : 0 ≤ β) :
    density q β ‖u‖ ‖v‖ ≤ 2^(q+β) *
      (density q β |u.re| |v.re| + density q β |u.im| |v.im|) := by
  have hp := zero_lt_one.trans_le hq
  have h := pow_triangle (norm_nonneg v) (abs_nonneg _) (abs_nonneg _)
    (Complex.norm_le_abs_re_add_abs_im v) (by positivity : 0 ≤ q+β)
  refine (mul_le_mul_of_nonneg_left h (rpow_nonneg (norm_nonneg u) (-β))).trans ?_
  rw [mul_left_comm, mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (compare_component (abs_nonneg _) (abs_nonneg _) (Complex.abs_re_le_norm u)
    (fun e => abs_eq_zero.mpr (hr (abs_eq_zero.mp e))) hq hβ)
    (compare_component (abs_nonneg _) (abs_nonneg _) (Complex.abs_im_le_norm u)
    (fun e => abs_eq_zero.mpr (hi (abs_eq_zero.mp e))) hq hβ)

end FLRW.Slope
