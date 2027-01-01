import FLRW.Flow.Recovery
import FLRW.Flow.Equation

/-! The initial value problem and (2.6) on the same solution. -/
noncomputable section
open Set
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s : ℝ} {u : Path d} {a : Amplitude d} {D : Data d}
  {f : ℝ → RField d}

theorem solvesFrom_iff (hs : 1/2 ≤ s) (hD : InData s D) (he : M.AmplitudeOf u a)
    (hf : M.ForceOf u f) (hc : (H d (s-1/2) 0).OnPath (fun y => complexify (f y))) :
    M.SolvesFrom s D u ↔ M.Orbit s u a ∧ a 0 = M.initialAmp D ∧ HC1 s 0 a ∧
      M.FlowIntegral a f ∧ EqOn u (M.recoverPath a) forwardTime := by
  constructor
  · rintro ⟨hu,rfl⟩
    have hi := (solves_iff_amplitudeEquation hs he hf hc).mp hu
    have h := hi.flow hf
    exact ⟨hi.orbit hs hf hc,he.trace.1,h.C1 hs hi.1 hc,h,
      he.unique_path (M.recoverPath_amplitude hs hi.1) (fun _ _ => rfl)⟩
  · rintro ⟨ho,h0,_⟩
    exact ⟨ho.1,he.trace.2.trans (by rw [h0,M.initialData_amp hs hD])⟩

theorem FlowIntegral.recover (hi : M.FlowIntegral a f) (hs : 1/2 ≤ s)
    (ha : (H d s 0).OnPath a) (hf : M.ForceOf (M.recoverPath a) f)
    (hc : (H d (s-1/2) 0).OnPath (fun y => complexify (f y))) :
    M.Orbit s (M.recoverPath a) a ∧
      M.SolvesFrom s (M.initialData (a 0)) (M.recoverPath a) ∧ HC1 s 0 a := by
  have he := M.recoverPath_amplitude hs ha
  have ho := (hi.amplitudeEquation hs he ha hf hc).orbit hs hf hc
  exact ⟨ho,⟨ho.1,he.trace.2⟩,hi.C1 hs ha hc⟩

end FLRW.Model
