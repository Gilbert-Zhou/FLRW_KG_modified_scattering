import FLRW.Push.Preimage

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

lemma rep_lines (hw : Rep W w) (z : Space d) :
    ∀ᵐ x ∂volume, ∀ᵐ t : ℝ ∂volume, w (x+t • z) = W (x+t • z) := by
  let f : Space d × ℝ → Space d := fun p => p.1+p.2 • z
  have hf : Measurable f := by unfold f; fun_prop
  have h := measurableSet_eq_fun (hw.1.measurable.comp hf)
    ((Lp.stronglyMeasurable W).measurable.comp hf)
  apply (Measure.ae_ae_comm (p:=fun x t => w (x+t • z) = W (x+t • z)) h).mpr
  filter_upwards with t
  have ht := (measurePreserving_add_right volume (t • z)).quasiMeasurePreserving.ae
    (p:=fun x => w x = W x) hw.2
  exact ht

namespace Model
variable (M : Model d)

lemma gamma_axis_meas (W : CField d) (G : Fin d → CField d) (i : Fin d) :
    Measurable (fun x => M.Gamma W G x i) := by
  simp_rw [← inner_axis]
  exact (show Continuous (fun z : Space d => inner ℝ z (axis i)) from
    continuous_id.inner continuous_const).measurable.comp (M.gamma_measurable W G)

lemma axis_null (hg : WeakGradient W G) (hw : Rep W w) (i : Fin d)
    {N : Set ℝ} (hm : MeasurableSet N) (hn : volume N = 0) :
    ∀ᵐ x ∂volume, W x ≠ 0 → M.Gamma W G x i ≠ 0 → M.phaseRate (W x) ∉ N := by
  refine ae_of_translated_lines (z:=axis i) ?_ ?_
  · simp only [imp_iff_not_or,ne_eq,not_not]
    have hW := (Lp.stronglyMeasurable W).measurable
    exact (measurableSet_eq_fun hW measurable_const).union
      ((measurableSet_eq_fun (M.gamma_axis_meas W G i) measurable_const).union
        (hm.preimage (M.phaseRate_cont.measurable.comp hW)).compl)
  filter_upwards [hg.lines hw (axis i),rep_lines hw (axis i)] with x hx he
  let f := fun t : ℝ => M.phaseRate (w (x+t • axis i))
  filter_upwards [hx,he,regular_preimage_null f hn] with t ht he' h ht' hw' hi
  have hw0 : w (x+t • axis i) ≠ 0 := by rwa [he']
  have hh := ht ht'
  rw [dirGrad_axis] at hh
  rw [← he']
  apply h _ hi
  rw [M.gamma_apply hw',← he']
  exact ((M.hasFDerivAt_norm_k hw0).comp_hasDerivAt t hh).const_mul M.κ

end Model
end FLRW
