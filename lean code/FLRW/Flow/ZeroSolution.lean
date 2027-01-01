import FLRW.Flow.Backward
import FLRW.Flow.Rotation

/-! Explicit zero trajectories in both variables and the reverse class. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ}

theorem inData_zero (s : ℝ) : InData s (0 : Data d) := by
  simp [InData,inH_zero]

theorem h_onPath_zero (s r : ℝ) : (H d s r).OnPath 0 := by
  refine ⟨fun t _ => inH_zero _ _,?_⟩
  intro t _
  simp [H,tendsto_const_nhds]

theorem data_onPath_zero (s : ℝ) : (DataSpace d s).OnPath 0 := by
  refine ⟨fun t _ => inData_zero _,?_⟩
  intro t _
  simp [DataSpace,dataNorm,tendsto_const_nhds]

theorem sectionRep_zero : SectionRep (d := d) 0 0 := by
  refine ⟨aestronglyMeasurable_zero,(integrable_zero (ST d) ℝ volume).locallyIntegrable.locallyIntegrableOn _,?_⟩
  filter_upwards with t
  exact (Lp.coeFn_zero ℝ 2 (volume : Measure (Space d))).symm

theorem weakSystem_zero (c D V : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (h : ∀ t, f t 0 = 0) :
    WeakSystem (d := d) c D V f 0 := by
  refine ⟨0,0,sectionRep_zero,sectionRep_zero,?_,?_⟩
  · simp only [Pi.zero_apply,h]
    exact (integrable_zero (ST d) ℝ volume).locallyIntegrable.locallyIntegrableOn (future d)
  intro ψ _
  simp [IntegralZero,h,IntegrableOn]

namespace Model
variable (M : Model d)

theorem solves_zero (s : ℝ) : M.Solves s 0 :=
  ⟨data_onPath_zero s,weakSystem_zero _ _ _ _ (fun _ => by simp)⟩

theorem linear_zero (s : ℝ) : M.Linear s 0 :=
  ⟨data_onPath_zero s,weakSystem_zero _ _ _ _ (fun _ => by simp)⟩

@[simp] theorem v_zero (t : ℝ) : M.v 0 t = 0 := by simp [v,rescale]

theorem amplitudeOf_zero : M.AmplitudeOf 0 0 := by
  intro y hy
  rw [M.v_zero,Pi.zero_apply,linearAt_iff (time_nonneg hy)]
  exact ⟨inH_zero _ _,M.spectral_zero (time_nonneg hy)⟩

theorem backward_zero (γ : ℝ) {L : ℝ} (hL : 0 ≤ L) : M.BackwardClass γ L 0 0 0 := by
  refine ⟨M.solves_zero (1/2),
    M.amplitudeOf_zero,?_,1,zero_lt_one,?_⟩
  · intro t _
    rw [M.v_zero]
    refine bounded_of_ae ?_ hL
    filter_upwards with x
    simp [hL]
  filter_upwards with y
  simp [Real.exp_nonneg]

end Model
end FLRW
