import FLRW.Analysis.Translation

/-! A volume preserving affine parametrization of lines parallel to any axis. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ}

abbrev Transverse (d : ℕ) := Fin d → ℝ

def lineAt (i : Fin (d+1)) (y : Transverse d) (t : ℝ) : Space (d+1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t y)

theorem lineAt_shift (i : Fin (d+1)) (y : Transverse d) (t h : ℝ) :
    lineAt i y (t+h) = lineAt i y t + h • axis i := by
  ext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp [lineAt,axis]
  simp [lineAt,axis,Fin.succAbove_ne]

theorem lineAt_volume (i : Fin (d+1)) :
    MeasurePreserving (fun p : ℝ × Transverse d => lineAt i p.2 p.1) volume volume := by
  have he := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  exact (PiLp.volume_preserving_toLp _).comp (he.symm _)

theorem lineAt_cont (i : Fin (d+1)) (y : Transverse d) : Continuous (lineAt i y) := by
  have he : lineAt i y = fun t => lineAt i y 0 + t • axis i := by
    funext t
    simpa only [zero_add] using lineAt_shift i y 0 t
  rw [he]
  fun_prop

theorem lineAt_integral (i : Fin (d+1)) {f : Space (d+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ y : Transverse d, ∫⁻ t, f (lineAt i y t) := by
  have he := lineAt_volume i
  have hm := hf.comp he.measurable
  rw [← he.lintegral_comp hf,Measure.volume_eq_prod]
  exact lintegral_prod_symm _ hm.aemeasurable

end FLRW
