import FLRW.Line.Square
import FLRW.Analysis.DifferenceCriterion

/-! From a classical derivative on lines to the distributional derivative.
All that is needed for domination is a square-integrable derivative. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {i : Fin d} {u v : CField d} {f g : Space d → ℂ}

theorem Rep.mem_two (hf : Rep u f) : MemLp f 2 volume :=
  (memLp_congr_ae hf.2).mpr (Lp.memLp u)

theorem Rep.norm_sq (hf : Rep u f) : (∫ x, ‖f x‖^2) = ‖u‖^2 := by
  rw [lp_two_sq]
  exact integral_congr_ae (hf.2.mono fun x hx => by simp only [hx])

theorem LineDeriv.strong (h : LineDeriv i f g) (hf : Rep u f) (hg : Rep v g) :
    Tendsto (fun t => dq i t u) (𝓝[≠] 0) (𝓝 v) := by
  have hi : Integrable (fun x => ‖g x‖^(2:ℝ)) := by
    simpa only [rpow_two] using
      (memLp_two_iff_integrable_sq_norm hg.1.aestronglyMeasurable).mp hg.mem_two
  obtain ⟨ha,hb,_⟩ := maxAlong_strong i hg.1.measurable (by norm_num : (1:ℝ) < 2) hi
  have hm : MemLp (maxAlong i g) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (maxAlong_meas i hg.1.measurable).aestronglyMeasurable]
    simpa only [rpow_two,Real.norm_eq_abs,sq_abs] using hb
  refine tendsto_dom (.of_forall fun t => (dq_rep i t hf.2).symm)
    (hm.const_smul (2:ℝ)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    filter_upwards [ha] with x hx
    rw [norm_smul,norm_inv,Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (h.increment hg.1 hx t) (by positivity : 0 ≤ |t|⁻¹)).trans_eq ?_
    rw [mul_comm 2 |t|,mul_assoc |t|,inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)]
  filter_upwards [hg.2] with x hx
  simpa only [zero_add,zero_smul,add_zero,hx] using (h x 0).tendsto_slope_zero

theorem LineDeriv.gradient_rep (h : LineDeriv i f g) (hf : Rep u f) (hg : Continuous g)
    (hm : MemLp g 2 volume) {G : Fin d → CField d} (hu : WeakGradient u G) : Rep (G i) g := by
  have hv : Rep (hm.toLp g) g := ⟨hg,hm.coeFn_toLp.symm⟩
  rwa [tendsto_nhds_unique (hu.dq_tendsto i) (h.strong hf hv)]

end FLRW
