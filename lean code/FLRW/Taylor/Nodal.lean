import FLRW.Taylor.Pointwise

/-! The zero-set convention is justified before the singular integral is estimated. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}

lemma complex_nodal {a v : ℝ → ℂ} (h : ∀ t, HasDerivAt a (v t) t) :
    ∀ᵐ t ∂volume, a t = 0 → v t = 0 := by
  have hc (P : ℂ →L[ℝ] ℝ) : ∀ᵐ t ∂volume, P (a t) = 0 → P (v t) = 0 :=
    Slope.derivative_on_zeros (f := fun t => P (a t))
      (fun t => P.hasFDerivAt.comp_hasDerivAt t (h t))
  filter_upwards [hc Complex.reCLM,hc Complex.imCLM] with t hr hi
  intro he
  apply Complex.ext
  · exact hr (by rw [he,map_zero])
  exact hi (by rw [he,map_zero])

lemma LineData.nodal (h : LineData i u f g b) : ∀ᵐ x ∂volume, f x = 0 → g x = 0 := by
  have hm : MeasurableSet {x | f x = 0 → g x = 0} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun h.rep.1.measurable measurable_const).compl.union
      (measurableSet_eq_fun h.cg.measurable measurable_const)
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hp := lineAt_volume i
    have he : MeasurableSet {p : ℝ × Transverse n |
        f (lineAt i p.2 p.1) = 0 → g (lineAt i p.2 p.1) = 0} := hp.measurable hm
    rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable hm,Measure.volume_eq_prod,
      Measure.ae_prod_iff_ae_ae he]
    apply (Measure.ae_ae_comm (p := fun t y => f (lineAt i y t) = 0 → g (lineAt i y t) = 0) he).mpr
    refine .of_forall fun y => complex_nodal (a := fun t => f (lineAt i y t))
      (v := fun t => g (lineAt i y t)) ?_
    have ht : lineAt i y = fun t => lineAt i y 0 + t • axis i := by
      funext t
      simpa only [zero_add] using lineAt_shift i y 0 t
    rw [ht]
    exact h.first _

end FLRW
