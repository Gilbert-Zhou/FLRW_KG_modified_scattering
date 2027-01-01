import FLRW.Moment.Integrable
open MeasureTheory Filter Topology FLRW
#check lintegral_liminf_le'
#check liminf_le_of_frequently_le'
#check ofReal_integral_eq_lintegral_ofReal
#print axioms lintegral_liminf_le'
#print axioms liminf_le_of_frequently_le'
#print axioms ofReal_integral_eq_lintegral_ofReal
example {d : ℕ} {f : ℕ → Space d → ℝ} {C : ℝ} (h : ∀ n, Integrable (f n))
    (hb : ∀ᶠ n in atTop, (∫ x, f n x) ≤ C) (hn : ∀ n x, 0 ≤ f n x) :
    (∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop) ≤ ENNReal.ofReal C := by
  refine (lintegral_liminf_le' fun n => (h n).aemeasurable.ennreal_ofReal).trans ?_
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hb] with n h'
  rw [← ofReal_integral_eq_lintegral_ofReal (h n) (.of_forall (hn n))]
  exact ENNReal.ofReal_le_ofReal h'
