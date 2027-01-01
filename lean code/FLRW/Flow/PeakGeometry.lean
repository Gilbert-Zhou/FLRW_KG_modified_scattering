import FLRW.Flow.Rotation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-! A local argument for the peak. A high superlevel set has a boundary
point. A small ball at that point sees both a change of modulus and
arbitrarily little change of the complex value. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s c r : ℝ} {u : CField d} {f : Space d → ℂ}

theorem Rep.exists_above (hf : Rep u f) (hu : c < supNorm u) :
    ∃ x, c < ‖f x‖ := by
  by_contra! h
  exact hu.not_ge (hf.bounded h).2

theorem Rep.peak_ball [NeZero d] (hf : Rep u f)
    (h0 : Tendsto f (cocompact (Space d)) (𝓝 0))
    (hc : 0 ≤ c) (hu : c < supNorm u) :
    ∃ x y : Space d, ∃ δ : ℝ, 0 < δ ∧ y ∈ Metric.ball x δ ∧ ‖f x‖ < ‖f y‖ ∧
      ∀ z ∈ Metric.ball x δ, ‖f z - f x‖ < ‖f x‖ - c := by
  obtain ⟨r,hr,hr'⟩ := exists_between hu
  have hp := hc.trans_lt hr
  let S := {x | r < ‖f x‖}
  have hne : S.Nonempty := hf.exists_above hr'
  have hnu : S ≠ univ := by
    have h := h0.norm
    rw [norm_zero] at h
    obtain ⟨x,hx⟩ := (h.eventually (gt_mem_nhds hp)).exists
    intro he
    have hm : x ∈ S := by rw [he]; exact mem_univ x
    exact (show r < ‖f x‖ from hm).asymm hx
  obtain ⟨x,hx⟩ := nonempty_frontier_iff.mpr ⟨hne,hnu⟩
  have he : r = ‖f x‖ := frontier_lt_subset_eq continuous_const hf.1.norm hx
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.1.continuousAt (x := x))
    (‖f x‖-c) (by linarith)
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hx) δ hδ
  refine ⟨x,y,δ,hδ,Metric.mem_ball.mpr (by rw [dist_comm]; exact hy'),he.symm.trans_lt hy,?_⟩
  intro z hz
  rw [← dist_eq_norm]
  exact hd (Metric.mem_ball.mp hz)

theorem phasor_arg_cancel (z : ℂ) : phasor (-z.arg) * z = (‖z‖:ℂ) := by
  have h : (‖z‖:ℂ) * phasor z.arg = z := Complex.norm_mul_exp_arg_mul_I z
  rw [phasor_neg,mul_comm,← div_eq_mul_inv,div_eq_iff (by simp [phasor]),h]

theorem phasor_on_interval {a b : ℝ} (hab : 2*π ≤ b-a) (z : ℂ) :
    ∃ t ∈ Icc a b, phasor t * z = (‖z‖:ℂ) := by
  obtain ⟨t,ht,he⟩ := phasor_periodic.exists_mem_Ico (by positivity) (-z.arg) a
  exact ⟨t,⟨ht.1,ht.2.le.trans (by linarith)⟩,by rw [← he,phasor_arg_cancel]⟩

theorem phasor_on_ball {x y : Space d} {δ : ℝ} (hδ : 0 < δ) (hy : y ∈ Metric.ball x δ)
    {a : Space d → ℝ} (ha : Continuous a) (h : 2*π ≤ |a x - a y|) (z : ℂ) :
    ∃ w ∈ Metric.ball x δ, phasor (a w) * z = (‖z‖:ℂ) := by
  have hp := (convex_ball x δ).isPreconnected
  have hx := Metric.mem_ball_self hδ (x := x)
  rcases le_total (a x) (a y) with h₁|h₁
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁)] at h
    obtain ⟨t,ht,he⟩ := phasor_on_interval h z
    obtain ⟨w,hw,hw'⟩ := hp.intermediate_value hx hy ha.continuousOn ht
    exact ⟨w,hw,by rw [hw',he]⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at h
    obtain ⟨t,ht,he⟩ := phasor_on_interval h z
    obtain ⟨w,hw,hw'⟩ := hp.intermediate_value hy hx ha.continuousOn ht
    exact ⟨w,hw,by rw [hw',he]⟩

end FLRW
