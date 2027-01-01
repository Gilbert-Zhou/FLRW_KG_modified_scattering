import FLRW.Bilinear.Term

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma Bounds.ordered (h : Bounds T e K) (hwv : ‖w‖ ≤ ‖v‖) (hv : ‖v‖ ≤ 1)
    (hw₀ : w = 0 → j = 0) (hv₀ : v = 0 → k = 0)
    (hs : ‖v-w‖ ≤ |z| * ‖j‖ + 2*|z|^2*D)
    (hd : ‖k-j‖ ≤ 2*|z| * D) (hl : ‖k-j‖ ≤ 2*|z| * L) :
    ‖T v k k - T w j j‖ ≤ 16*K*(budget e ‖w‖ ‖j‖ D z+budget e ‖v‖ ‖k‖ L z) := by
  have h₁ := h.fixed hwv hv hw₀ hs
  have hp := mul_nonneg h.nonneg (budget_nn e (norm_nonneg w) (norm_nonneg j) D z)
  have hq := mul_nonneg h.nonneg (budget_nn e (norm_nonneg v) (norm_nonneg k) L z)
  refine (split_term v w k j T).trans ?_
  rcases le_total ‖j‖ ‖k‖ with hx|hx
  · have h₂ := h.moving le_rfl hv (norm_nonneg v) (norm_nonneg k)
      (fun hz => by rw [hv₀ (norm_eq_zero.mp hz),norm_zero]) hx le_rfl hl
    linarith only [hp,hq,h₁,h₂]
  have h₂ := h.moving hwv hv (norm_nonneg w) (norm_nonneg j)
    (fun hz => by rw [hw₀ (norm_eq_zero.mp hz),norm_zero]) le_rfl hx hd
  linarith only [hp,hq,h₁,h₂]

def RegularPoint (i : Fin d) (f g b : Space d → ℂ) (x : Space d) : Prop :=
  dirMax i (fun w => ENNReal.ofReal ‖b w‖) x < ⊤ ∧ (f x = 0 → g x = 0)

def majorant (e : ℝ) (i : Fin d) (f g b : Space d → ℂ) (x : Space d) (z : ℝ) :=
  budget e ‖f x‖ ‖g x‖ (maxAlong i b x) z

lemma majorant_nn (e : ℝ) (i : Fin d) (f g b : Space d → ℂ) (x : Space d) (z : ℝ) :
    0 ≤ majorant e i f g b x z := budget_nn _ (norm_nonneg _) (norm_nonneg _) _ _

lemma majorant_meas (e : ℝ) (hd : LineData i u f g b) :
    Measurable (Function.uncurry (majorant e i f g b)) := by
  have hf := hd.rep.1.measurable
  have hg := hd.cg.measurable
  have hm := maxAlong_meas i hd.cb.measurable
  unfold Function.uncurry majorant budget size speed
  fun_prop

end FLRW.Bilinear
