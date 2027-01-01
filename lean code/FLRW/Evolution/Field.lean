import FLRW.Composition.Joint
import FLRW.Flow.Bounded

/-! The actual displacement and vector field in logarithmic time. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
variable {d : ℕ} {y s r : ℝ} {x : CField d} {u : Path d} {a : Amplitude d}

lemma InH.half (h : InH s r x) (hs : 1/2 < s) : InH (1/2) 0 x := h.lower hs 0

namespace Model
variable {M : Model d}

def disp (M : Model d) (y : ℝ) (x : CField d) : RField d :=
  (M.linearData (time y) x).1

def forcing (M : Model d) (y : ℝ) (x : CField d) := M.powerField (M.disp y x)
def rhs (M : Model d) (y : ℝ) (x : CField d) := M.logRate y • M.source (time y) (M.forcing y x)
def fade (M : Model d) (y : ℝ) := exp ((1-M.β)*y)

lemma fade_pos (M : Model d) (y : ℝ) : 0 < M.fade y := exp_pos _
lemma fade_cont (M : Model d) : Continuous M.fade := by unfold fade; fun_prop
lemma fade_le (hb : 1 ≤ M.β) (hy : 0 ≤ y) : M.fade y ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hy)

lemma abs_logRate (M : Model d) (y : ℝ) : |M.logRate y| = |M.lam| * M.fade y := by
  rw [logRate,abs_mul,abs_of_pos (exp_pos _)]
  rfl

lemma amplitude_disp (he : M.AmplitudeOf u a) (hy : 0 ≤ y) :
    M.disp y (a y) = (M.v u (time y)).1 := by
  obtain ⟨hw,hs⟩ := (linearAt_iff (time_nonneg hy)).mp (he y hy)
  rw [disp,(M.linearData_spec (time_nonneg hy) hw).unique_data hs]

lemma amplitude_force (he : M.AmplitudeOf u a) (hy : 0 ≤ y) :
    M.forcing y (a y) = M.actualForce u y := by
  rw [forcing,amplitude_disp he hy,actualForce]

lemma amplitude_rhs (he : M.AmplitudeOf u a) (hy : 0 ≤ y) :
    M.rhs y (a y) = M.slope (M.actualForce u) y := by
  rw [rhs,amplitude_force he hy,slope,logForce]

lemma disp_bound (M : Model d) (hs : 1/2 < s) (hy : 0 ≤ y) (hx : InH s r x) :
    HBound s r (complexify (M.disp y x)) (√M.energyBound * hNorm s r x) :=
  (M.linearData_spec (time_nonneg hy) (hx.half hs)).position (time_nonneg hy) hx

lemma disp_sub (M : Model d) (hy : 0 ≤ y) {z : CField d}
    (hx : InH (1/2) 0 x) (hz : InH (1/2) 0 z) :
    ‖M.disp y x-M.disp y z‖ ≤ √M.energyBound * ‖x-z‖ :=
  ((M.linearData_spec (time_nonneg hy) hx).sub (M.linearData_spec (time_nonneg hy) hz)).position_L2
    (time_nonneg hy)

lemma disp_fixed (M : Model d) (hx : InH (1/2) 0 x) :
    ContinuousOn (fun t => M.disp t x) forwardTime := by
  have h := real_continuousOn (data_onPath_fst (M.wave_onPath hx hx)) (by norm_num)
  simp only [disp,linearData,dite_eq_left hx]
  exact h.comp time_cont.continuousOn (fun _ hy => time_nonneg hy)

end Model
end FLRW
