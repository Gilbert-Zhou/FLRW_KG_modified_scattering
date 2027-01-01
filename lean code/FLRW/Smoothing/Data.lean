import FLRW.Smoothing.Direction
import FLRW.Smoothing.Order

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
variable {d : ℕ} {s : ℝ} {u : CField d}

theorem InH.smoothData (hu : InH (s+1+1) 0 u) (hs : (d:ℝ)/2 < s) :
    SmoothData u (representative u) := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hi := (hu.fourier_L1 (by linarith)).1
  have hr := representative_rep hi
  refine ⟨hr,?_⟩
  intro i
  obtain ⟨G,hG⟩ := inH_one_iff.mp (hu.mono (by linarith) le_rfl)
  have hv := (hG.derivative_bound hu i).1
  obtain ⟨B,hB⟩ := inH_one_iff.mp (hv.mono (by linarith) le_rfl)
  have hw := (hB.derivative_bound hv i).1
  have hi' := (hv.fourier_L1 (by linarith)).1
  have hi'' := (hw.fourier_L1 hs).1
  have hr' := representative_rep hi'
  have hr'' := representative_rep hi''
  exact ⟨_,_,hr,hG.line i hi hi',hB.line i hi' hi'',hr'.1,hr''.1,hr'.mem_two,hr''.mem_two⟩

namespace Smoothing

theorem heat_smooth {ε : ℝ} (he : 0 < ε) (u : CField d) :
    SmoothData (heat ε u) (representative (heat ε u)) :=
  (heat_high he (by positivity : 0 ≤ (d:ℝ)/2+1+1+1) u).smoothData (by linarith)

def regular (n : ℕ) (u : CField d) := heat ((n:ℝ)+1)⁻¹ u

theorem regular_smooth (n : ℕ) (u : CField d) :
    SmoothData (regular n u) (representative (regular n u)) :=
  heat_smooth (by positivity) _

theorem regular_bound {r : ℝ} (hu : InH s r u) (n : ℕ) :
    HBound s r (regular n u) (hNorm s r u) := heat_bound hu _

theorem regular_tendsto (u : CField d) : Tendsto (fun n => regular n u) atTop (𝓝 u) := by
  have hl : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht := ((heat_cont u).tendsto 0).comp hl.inv_tendsto_atTop
  rw [heat_zero] at ht
  exact ht

end Smoothing
end FLRW
