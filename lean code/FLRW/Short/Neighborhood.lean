import FLRW.Short.Data

noncomputable section
open Set Filter Topology
namespace FLRW.Model.Window
variable {d : ℕ} {M : Model d} {s C R : ℝ} {D : Data d}
  (h : M.Window s 0 C R forwardTime)
include h

theorem small_mem (E F : Set ℝ) (hd : InData s D) (hn : M.traceConst * dataNorm s D ≤ R/4) :
    D ∈ M.shortDomain s R E F := by
  have hx := (M.initialAmp_bound (h.ctl.regular.half M).le hd).mono hn
  have hD : D ∈ M.traceBall s R := ⟨hd,hx.mono (by linarith [h.rad])⟩
  obtain ⟨hi,he⟩ := h.short_data hD E F
  refine ⟨hD,hi,?_⟩
  rw [he]
  exact (h.short_bound hD.2 E F).mono (by linarith [hx.2])

theorem short_neighborhood (hr : 0 < R) (E F : Set ℝ) :
    (DataSpace d s).Neighborhood 0 (M.shortDomain s R E F) := by
  have hp := M.traceConst_pos
  refine ⟨h.small_mem E F (inData_zero s) ?_,fun _ hD => hD.1.1,
    R/4/M.traceConst,by positivity,?_⟩
  · simpa [dataNorm] using (by linarith : (0:ℝ) ≤ R/4)
  · intro D hD
    have hn : dataNorm s (D-0) < R/4/M.traceConst := hD.2
    rw [sub_zero] at hn
    exact h.small_mem E F hD.1 ((lt_div_iff₀' hp).mp hn).le

lemma short_mapsTo (E F : Set ℝ) :
    MapsTo (M.shortData s R E F) (M.shortDomain s R E F) (M.shortDomain s R F E) := by
  intro D hD
  exact ⟨hD.2,by rw [h.short_inv hD]; exact hD.1⟩

theorem short_homeo (E F : Set ℝ) :
    (DataSpace d s).HomeoOn (DataSpace d s) (M.shortData s R E F) (M.shortData s R F E)
      (M.shortDomain s R E F) (M.shortDomain s R F E) :=
  ⟨(h.short_data_maps E F).mono (fun _ hD => hD.1),
    (h.short_data_maps F E).mono (fun _ hD => hD.1),
    h.short_mapsTo E F,h.short_mapsTo F E,fun _ hD => h.short_inv hD,fun _ hD => h.short_inv hD⟩

end FLRW.Model.Window
