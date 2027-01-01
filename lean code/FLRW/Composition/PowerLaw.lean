import FLRW.Composition.Transfer
import FLRW.Analysis.HLimits

noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW
open Smoothing Dyadic
variable {d : ℕ} {a s r A : ℝ} {u v : CField d} {F : ℂ → ℂ} {M : Model d}

structure PowerLaw (M : Model d) (F : ℂ → ℂ) : Prop where
  cont : Continuous F
  zero : F 0 = 0
  lip : ∀ B : ℝ, DiscLip F B (M.p * B^M.k)
  tame : ∀ b : ℝ, M.CompOrder b → ∃ C, 0 ≤ C ∧ PowerTame d b M.k C F

namespace Model

lemma polar_law (M : Model d) : PowerLaw M M.polarPower :=
  ⟨M.polarPower_cont,by simp [polarPower],fun _ _ _ => M.polarPower_lipschitz,
    fun _ => M.polar_tame⟩

lemma magnitude_law (M : Model d) : PowerLaw M M.magnitude := by
  refine ⟨continuous_iff_continuousAt.mpr (fun z => (M.magnitude_deriv z).continuousAt),
    by simp [magnitude,zero_rpow M.p_pos.ne'],?_,fun _ => M.magnitude_tame⟩
  intro B x y hx hy
  apply (convex_closedBall (0:ℂ) B).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (M.magnitude_deriv z).hasFDerivWithinAt) _
    (by simpa using hy) (by simpa using hx)
  intro z hz
  have h : ‖z‖ ≤ B := by simpa using hz
  exact (M.magnitudeD_norm z).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) h M.k_pos.le) M.p_pos.le)

lemma CompOrder.higher (h : M.CompOrder s) : ∃ a, s < a ∧ M.CompOrder a ∧ a ≤ 4 := by
  obtain ⟨a,ha,ha'⟩ := exists_between h.2
  exact ⟨a,ha,⟨h.1.trans ha,ha'⟩,by linarith [(lt_min_iff.mp ha').1]⟩

end Model

namespace PowerLaw

lemma acts (h : PowerLaw M F) (ha : 0 ≤ A) (hu : u ∈ ball d A) : ∃ v, Acts F u v :=
  (h.lip A).exists_act ha (mul_nonneg M.p_pos.le (rpow_nonneg ha _)) h.zero h.cont hu

lemma damped (h : PowerLaw M F) (ho : M.CompOrder a) (ha : a ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ u v : CField d,
      u ∈ ball d A → Acts F u v → Damped a (C*A^M.k) u v := by
  obtain ⟨Q,hq,hQ⟩ := transfer d (zero_lt_one.trans ho.1).le ha
  obtain ⟨C,hc,hC⟩ := h.tame a ho
  have hp := M.p_pos
  have hq' := zero_lt_one.trans_le hq
  refine ⟨(M.p+C*Q)*3^M.k,by positivity,?_⟩
  intro A hA u v hu hv
  have hp' := rpow_nonneg (show 0 ≤ 3*A by positivity) M.k
  have hh : HighBound d F a (3*A) (C*(3*A)^M.k) :=
    fun f hf hb => hC f _ (by positivity) hf hb
  refine (hQ _ _ _ _ hA (mul_nonneg hp.le hp') (mul_nonneg hc hp') (h.lip _) hh _ _ hu hv).mono ?_
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3) hA]
  exact le_of_eq (by ring)

end PowerLaw
end FLRW
