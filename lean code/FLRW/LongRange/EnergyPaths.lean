import FLRW.LongRange.EnergyScale
import FLRW.LongRange.AC
import FLRW.Flow.Paths
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Continuity of the quadratic energy follows from the actual H¹×L² path.
The weak velocity equation justifies the mass correction chain rule. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {s r : ℝ} {u : Path d} {a : Amplitude d}
  {G : ℝ → Fin d → CField d} {M : Model d}

theorem hNorm_continuousOn (ha : (H d s r).OnPath a) :
    ContinuousOn (fun t => hNorm s r (a t)) forwardTime := by
  obtain ⟨A,hA,he⟩ := onPath_coords ha
  exact hA.norm.continuousOn.congr fun t ht => by simp only [he _ ht,norm_coord]

namespace Model

theorem EnergySolution.first (hu : M.EnergySolution u) :
    (H d 1 0).OnPath (fun t => complexify (u t).1) := by
  have h := data_onPath_fst hu.1
  norm_num at h
  exact h

theorem EnergySolution.c1 (hu : M.EnergySolution u) :
    ContinuousOn (fun t => (u t).1) forwardTime := real_continuousOn hu.first zero_le_one

theorem EnergySolution.c2 (hu : M.EnergySolution u) :
    ContinuousOn (fun t => (u t).2) forwardTime :=
  real_continuousOn (data_onPath_snd hu.1) (sub_nonneg.mpr le_rfl)

theorem EnergySolution.velocity (hu : M.EnergySolution u) :
    ContDiffOn ℝ 1 (fun t => (u t).1) forwardTime ∧
      ∀ t > (0:ℝ), HasDerivAt (fun z => (u z).1) (u t).2 t := by
  let g := fun y : ℝ => (u (max y 0)).2
  have hg : Continuous g :=
    hu.c2.comp_continuous (continuous_id.max continuous_const) (fun y => show 0 ≤ max y 0 from le_max_right y 0)
  let F := fun t => (u 0).1 + ∫ z in (0:ℝ)..t, g z
  have hd (t : ℝ) : HasDerivAt F (g t) t :=
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have hc : ContDiff ℝ 1 F :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by
      rw [show deriv F = g from funext fun t => (hd t).deriv]; exact hg⟩
  have eq (t : ℝ) (ht : 0 ≤ t) : (u t).1 = F t := by
    have he : EqOn g (fun z => (u z).2) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      intro z hz
      simp [g,max_eq_left hz.1]
    unfold F
    rw [intervalIntegral.integral_congr he,
      WeakSystem.velocity_integral hu.2 hu.c1 hu.c2 le_rfl ht,add_sub_cancel]
  refine ⟨hc.contDiffOn.congr eq,?_⟩
  intro t ht
  have h := hd t
  rw [show g t = (u t).2 from by simp [g,max_eq_left ht.le]] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds ht] with y hy
  exact eq y hy

theorem EnergySolution.E₀_cont (hu : M.EnergySolution u)
    (hg : ∀ t ≥ (0:ℝ), WeakGradient (complexify (u t).1) (G t)) :
    ContinuousOn (fun t => M.E₀ t (u t) (gradNorm (G t))) forwardTime := by
  have hc : ContinuousOn (fun t => gradNorm (G t)^2) forwardTime := by
    apply (((hNorm_continuousOn hu.first).pow 2).sub (hu.c1.norm.pow 2)).congr
    intro t ht
    simp only [Pi.sub_apply,Pi.pow_apply,(hg t ht).energy,norm_complexify,add_sub_cancel_left]
  exact (((hu.c2.norm.pow 2).add (M.speedSq_cont.mul hc)).add
    (continuousOn_const.mul (hu.c1.norm.pow 2))).div_const _

theorem EnergySolution.correction_ac (hu : M.EnergySolution u) :
    ACForward (fun t => M.energyCorrection t (u t)) := by
  have hT : ContDiff ℝ 1 T := by unfold T; fun_prop
  have hc : ContDiffOn ℝ 1 (fun t => M.q / (2*T t^2)) forwardTime :=
    contDiffOn_const.div (contDiffOn_const.mul (hT.contDiffOn.pow 2))
      (fun _ ht => mul_ne_zero two_ne_zero (pow_ne_zero _ (T_pos ht).ne'))
  exact ac_of_smooth (hc.mul (hu.velocity.1.norm_sq ℝ))

theorem EnergySolution.correction_deriv (hu : M.EnergySolution u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => M.energyCorrection y (u y))
      (-M.q / T t ^ 3 * ‖(u t).1‖^2 + M.q / T t^2 * inner ℝ (u t).1 (u t).2) t := by
  have hT := T_pos ht.le
  have h := ((hasDerivAt_const t M.q).div (((hasDerivAt_T t).pow 2).const_mul 2)
    (by dsimp; positivity)).mul (hu.velocity.2 t ht).norm_sq
  convert h using 1
  · rfl
  dsimp
  field_simp
  ring

end Model
end FLRW
