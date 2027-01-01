import FLRW.Linear.Frequency
import FLRW.Linear.TailContinuity

/-! The angular WKB phase and its normalization at infinity (lemma 2.1). -/
noncomputable section
open Filter Topology Set MeasureTheory Real
namespace FLRW

def halfStrip (X : Type*) : Set (ℝ × X) := {z | 0 ≤ z.1}

namespace Model
variable {d : ℕ} (M : Model d) {t : ℝ}

def linearPhase (t : ℝ) (ξ : Space d) : ℝ :=
  M.m*t - ∫ y in Ioi t, (M.omega y ξ - M.m)

theorem speedSq_pos (ht : 0 ≤ t) : 0 < M.speedSq t :=
  Real.rpow_pos_of_pos (T_pos ht) _

theorem speedSq_integrable (ht : 0 ≤ t) : IntegrableOn M.speedSq (Ioi t) volume :=
  integrableOn_Tpow (by linarith [M.expansion] : -2*M.α < -1) ht

theorem speedSq_integral (ht : 0 ≤ t) :
    (∫ y in Ioi t, M.speedSq y) = T t ^ (-M.σ) / M.σ := by
  rw [← integral_Tpow M.σ_pos ht, show -M.σ - 1 = -2*M.α by unfold σ; ring]
  rfl

theorem phase_integrable (ht : 0 ≤ t) (ξ : Space d) :
    IntegrableOn (fun y => M.omega y ξ - M.m) (Ioi t) volume := by
  have hm : ContinuousOn (fun y => M.omega y ξ - M.m) (Ioi t) :=
    fun y hy => ((M.omega_continuousAt_time (ht.trans (le_of_lt
      (show t < y from hy))) ξ).sub continuousAt_const).continuousWithinAt
  apply ((M.speedSq_integrable ht).const_mul (‖ξ‖ ^ 2 / (2*M.m))).mono'
    (hm.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with y hy
  have hy' : 0 ≤ y := ht.trans (le_of_lt (show t < y from hy))
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (M.mass_le_omega hy' ξ))]
  exact M.omega_sub_le hy' ξ

theorem phase_error (ht : 0 ≤ t) (ξ : Space d) :
    |M.linearPhase t ξ - M.m*t| ≤ T t ^ (-M.σ) * ‖ξ‖^2 / (2 * M.m * M.σ) := by
  have hI := M.phase_integrable ht ξ
  have h₁ : 0 ≤ ∫ y in Ioi t, (M.omega y ξ - M.m) :=
    setIntegral_nonneg measurableSet_Ioi (fun y hy =>
      sub_nonneg.mpr (M.mass_le_omega (ht.trans (le_of_lt (show t < y from hy))) ξ))
  have h₂ := setIntegral_mono_on hI
    ((M.speedSq_integrable ht).const_mul (‖ξ‖^2 / (2*M.m))) measurableSet_Ioi
    (fun y hy => M.omega_sub_le (ht.trans (le_of_lt (show t < y from hy))) ξ)
  rw [integral_const_mul, M.speedSq_integral ht] at h₂
  rw [linearPhase,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg h₁]
  exact h₂.trans_eq (by ring)

theorem linearPhase_deriv (ht : 0 ≤ t) (ξ : Space d) :
    HasDerivWithinAt (fun y => M.linearPhase y ξ) (M.omega t ξ) forwardTime t := by
  have hc : ContinuousOn (fun y => M.omega y ξ - M.m) (Ici 0) :=
    fun y hy => ((M.omega_continuousAt_time hy ξ).sub continuousAt_const).continuousWithinAt
  have hd := ((hasDerivAt_id' t).const_mul M.m).hasDerivWithinAt.sub
    (hasDerivWithinAt_tail hc (M.phase_integrable le_rfl ξ) ht)
  rw [show M.m*1 - -(M.omega t ξ - M.m) = M.omega t ξ by ring] at hd
  exact hd

@[simp] theorem linearPhase_neg (t : ℝ) (ξ : Space d) :
    M.linearPhase t (-ξ) = M.linearPhase t ξ := by simp [linearPhase]

theorem linearPhase_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.linearPhase z.1 z.2) (halfStrip (Space d)) := by
  unfold linearPhase
  refine ContinuousOn.sub (continuousOn_const.mul continuousOn_fst) ?_
  refine tail_continuousOn (l := Prod.fst) (A := halfStrip (Space d))
    (f := fun (z : ℝ × Space d) y => M.omega y z.2 - M.m)
    continuousOn_fst (fun _ hz => hz) (fun z _ => (M.phase_integrable (t := 0) le_rfl z.2).1) ?_ ?_
  · intro y _
    exact ((M.omega_continuous y).comp continuous_snd).continuousOn.sub continuousOn_const
  · intro z _
    let K := ‖z.2‖ + 1
    refine ⟨fun y => K^2/(2*M.m) * M.speedSq y,
      (M.speedSq_integrable le_rfl).const_mul _, ?_⟩
    have hn : Tendsto (fun w : ℝ × Space d => ‖w.2‖) (𝓝[halfStrip (Space d)] z) (𝓝 ‖z.2‖) :=
      continuous_snd.norm.continuousWithinAt
    filter_upwards [hn.eventually_lt_const (show ‖z.2‖ < K by unfold K; linarith)]
      with w hw
    intro y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (M.mass_le_omega hy.le w.2))]
    refine (M.omega_sub_le hy.le w.2).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hw.le 2) (mul_pos (by norm_num) M.mass).le)
      (M.speedSq_pos hy.le).le

end Model
end FLRW
