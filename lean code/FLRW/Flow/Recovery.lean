import FLRW.Flow.Initial
import FLRW.Flow.Nonlinear

/-! Canonical reconstruction, agreement of the traces at t=0, and the
physical comparison solution. -/
noncomputable section
open Set MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s t : ℝ} {u v : Path d} {a b : Amplitude d} {w : CField d}

open Classical in
def linearData (M : Model d) (t : ℝ) (x : CField d) : Data d :=
  if h : InH (1/2) 0 x then M.wave h t else 0

theorem linearData_spec (M : Model d) (ht : 0 ≤ t) (hw : InH (1/2) 0 w) :
    M.Spectral t w (M.linearData t w) := by
  rw [linearData,dite_eq_left hw]
  exact M.wave_spec hw ht

def recoverPath (M : Model d) (a : Amplitude d) : Path d :=
  M.unscale (fun t => M.linearData t (a (ell t)))

theorem recoverPath_v (M : Model d) (a : Amplitude d) (ht : 0 ≤ t) :
    M.v (M.recoverPath a) t = M.linearData t (a (ell t)) :=
  M.v_unscale (fun z => M.linearData z (a (ell z))) ht

theorem recoverPath_amplitude (M : Model d) (hs : 1/2 ≤ s) (ha : (H d s 0).OnPath a) :
    M.AmplitudeOf (M.recoverPath a) a := by
  intro y hy
  have hw := InH.mono (ha.1 y hy) hs le_rfl
  rw [M.recoverPath_v _ (time_nonneg hy),ell_time]
  exact (linearAt_iff (time_nonneg hy)).mpr ⟨hw,M.linearData_spec (time_nonneg hy) hw⟩

theorem AmplitudeOf.unique_path (he : M.AmplitudeOf u a) (he' : M.AmplitudeOf v b)
    (h : EqOn a b forwardTime) : EqOn u v forwardTime := by
  intro t ht
  have e := he.spectral t ht
  rw [h (ell_nonneg ht)] at e
  exact (scaleEquiv d M.h ht).injective (e.unique_data (he'.spectral t ht))

theorem AmplitudeOf.trace (he : M.AmplitudeOf u a) :
    a 0 = M.initialAmp (u 0) ∧ u 0 = M.initialData (a 0) := by
  have h := he 0 le_rfl
  rw [time_zero,linearAt_iff le_rfl] at h
  have hz := h.2.unique_data (M.initialData_spec le_rfl h.1)
  have hd : u 0 = M.initialData (a 0) := (scaleEquiv d M.h (t := 0) le_rfl).injective hz
  exact ⟨by rw [hd,M.initialAmp_data le_rfl h.1],hd⟩

theorem recoverPath_linear (M : Model d) (hs : 1/2 ≤ s) (hw : InH s 0 w) :
    M.PhysicalLinear s (M.recoverPath (fun _ => w)) := by
  have he := hw.mono hs le_rfl
  have heq : M.recoverPath (fun _ => w) = M.unscale (M.wave he) := by
    simp only [recoverPath,linearData,dite_eq_left he]
  rw [heq]
  have h := M.wave_linear hs he hw
  exact ⟨onPath_scaled h.1 (-M.h),M.physical_of_reduced h.2⟩

theorem PhysicalLinear.linear (h : M.PhysicalLinear s u) : M.Linear s (M.v u) :=
  ⟨(M.v_onPath_iff _ _).mpr h.1, M.reduced_of_physical h.2⟩

theorem PhysicalLinear.amplitude (h : M.PhysicalLinear s u) (hs : 1/2 ≤ s) :
    ∃ w : CField d, InH s 0 w ∧ M.AmplitudeOf u (fun _ => w) := by
  obtain ⟨w,hw,he⟩ := h.linear.constant_spectral hs
  exact ⟨w,hw,fun _ hy => (linearAt_iff (time_nonneg hy)).mpr
    ⟨hw.mono hs le_rfl,he _ (time_nonneg hy)⟩⟩

end FLRW.Model
