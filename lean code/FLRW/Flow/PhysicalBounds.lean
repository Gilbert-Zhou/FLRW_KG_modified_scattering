import FLRW.Flow.PhysicalStep
import FLRW.Flow.Exclusion

/-! Restore the physical estimates from (3.5) and the control at the
top order on a forward trajectory. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b η C A δ : ℝ} {u : Path d}
  {a : Amplitude d} {W : CField d}

theorem PairBounds.physical (h : M.PairBounds s b η C δ u a W)
    (hb : Suborder d s b) (hr : M.Rate s b η) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hδ : δ ∈ Icc (0:ℝ) 1) (he : M.AmplitudeOf u a) (htop : TopControl s η (A*δ) a) :
    M.PhysicalBounds s b η (M.freeCost*A+C) δ u W := by
  refine ⟨h.2.1,?_⟩
  intro t ht
  have hy := ell_nonneg ht
  obtain ⟨ha',hv,h1,h2⟩ := h.2.2 _ hy
  rw [time_ell ht] at hv h1
  refine ⟨hv,?_,?_⟩
  · have hj := mul_nonneg (mul_nonneg M.freeCost_nonneg ha) hδ.1
    linarith [hNorm_nonneg b 0 (a 0),supNorm_nonneg (a (ell t))]
  intro r hrr
  have hs : 0 < s := by linarith [M.d_pos,hb.1,hb.2]
  have hsr : r ∈ Icc (0:ℝ) s := ⟨hrr.1,hrr.2.trans hb.2.le⟩
  have hY := (h2 r hrr).mono (M.profile_scale hs hsr ht hc hδ η)
  have hE := (he.spectral t ht).physical_step ht hs hsr hr.1.le
    (mul_nonneg ha hδ.1) (htop _ hy) hY
  rw [← mul_assoc M.freeCost A δ,← add_mul] at hE
  exact hE

theorem PhysicalBounds.enlarge {D ε : ℝ} (h : M.PhysicalBounds s b η C δ u W)
    (he : C * δ ≤ D * ε) : M.PhysicalBounds s b η D ε u W := by
  refine ⟨h.1,?_⟩
  intro t ht
  obtain ⟨hb,hc,hh⟩ := h.2 t ht
  refine ⟨hb,hc.trans he,?_⟩
  intro r hr
  have hd := mul_le_mul_of_nonneg_right he (rpow_nonneg (T_pos ht).le (-M.ρ s r+3*η))
  exact ⟨(hh r hr).1.mono hd,fun h => ((hh r hr).2 h).mono hd⟩

end FLRW.Model
