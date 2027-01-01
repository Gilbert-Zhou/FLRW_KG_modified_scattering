import FLRW.Bilinear.Budget

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma Bounds.meas (h : Bounds T e K) (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1) :
    Measurable (term T f g) := by
  classical
  let s := {x | f x ≠ 0}
  have hs : MeasurableSet s := (measurableSet_eq_fun hd.rep.1.measurable measurable_const).compl
  have ha : ContinuousOn (term T f g) s := by
    intro x hx
    have hc : ContinuousAt (T ∘ f) x := (h.smooth _ (norm_pos_iff.mpr hx) (hf _)).continuousAt.comp
      hd.rep.1.continuousAt
    exact ((hc.clm_apply hd.cg.continuousAt).clm_apply hd.cg.continuousAt).continuousWithinAt
  have hb : ContinuousOn (term T f g) sᶜ := by
    refine (continuousOn_const (c:=(0:ℂ))).congr ?_
    intro x hx
    have hx' : f x = 0 := not_ne_iff.mp hx
    simp [term,hx',h.zero]
  simpa only [Set.piecewise_same] using ha.measurable_piecewise hb hs

lemma Bounds.norm_mass (h : Bounds T e K) (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hA : Mass (amplitude e f g) A) : Mass (fun x => ‖term T f g x‖^2) (K^2*A) := by
  have ht : Mass (fun x => K^2 * amplitude e f g x) (K^2*A) := by
    refine ⟨hA.1.const_mul _,?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hA.2 (sq_nonneg _)
  refine mass_of_le ((h.meas hd hf).norm.pow_const 2) (fun _ => sq_nonneg _) ht (.of_forall ?_)
  intro x
  rw [amplitude,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.diagonal (hf _) _) _

lemma Bounds.exists_field (h : Bounds T e K) (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hA : Mass (amplitude e f g) A) :
    ∃ U : CField d, (U : Space d → ℂ) =ᵐ[volume] term T f g ∧ ‖U‖^2 ≤ K^2*A := by
  have hm := h.norm_mass hd hf hA
  have hv := (memLp_two_iff_integrable_sq_norm (h.meas hd hf).aestronglyMeasurable).mpr hm.1
  refine ⟨_,hv.coeFn_toLp,?_⟩
  rw [lp_two_sq,integral_congr_ae (show (fun x => ‖hv.toLp _ x‖^2) =ᵐ[volume]
      (fun x => ‖term T f g x‖^2) from hv.coeFn_toLp.mono fun x hx => congrArg (fun v : ℂ => ‖v‖^2) hx)]
  exact hm.2

end FLRW.Bilinear
