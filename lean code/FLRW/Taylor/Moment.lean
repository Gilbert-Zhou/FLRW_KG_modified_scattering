import FLRW.Taylor.Symbol

/-! Integrability of the one dimensional weighted Fourier symbols. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {m : ℝ → ℂ} {S α β C : ℝ}

def kernel (m : ℝ → ℂ) (S a z : ℝ) := diffWeight S z * ‖m (z*a)‖^2
def moment (m : ℝ → ℂ) (S : ℝ) := ∫ z, kernel m S 1 z

lemma kernel_nn (m : ℝ → ℂ) (S a z : ℝ) : 0 ≤ kernel m S a z :=
  mul_nonneg (diffWeight_nonneg _ _) (sq_nonneg _)

lemma kernel_meas (hm : Continuous m) (S a : ℝ) : Measurable (kernel m S a) :=
  (diffWeight_meas S).mul ((hm.comp (continuous_id.mul continuous_const)).norm.pow 2).measurable

lemma kernel_le {z : ℝ} (hz : 0 < |z|) (hm : ‖m z‖ ≤ C * |z|^α) (S : ℝ) :
    kernel m S 1 z ≤ C^2 * |z|^(2*(α-S)-1) := by
  rw [kernel, mul_one,diffWeight]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2)
    (rpow_nonneg (abs_nonneg _) _)).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast (abs_nonneg _),Nat.cast_ofNat,mul_left_comm,← rpow_add hz,
    show -1-2*S+α*2=2*(α-S)-1 by ring]

lemma kernel_int (hm : Continuous m) (hs : 0 < S) (ha : S < α) (hb : β < S)
    (h1 : ∀ z : ℝ, |z| ≤ 1 → ‖m z‖ ≤ C*|z|^α)
    (h2 : ∀ z : ℝ, 1 < |z| → ‖m z‖ ≤ C*|z|^β) :
    Integrable (kernel m S 1) := by
  let A := 2*(α-S)
  let B := 2*(S-β)
  have hp : 0 < A := by unfold A; linarith
  have hq : 0 < B := by unfold B; linarith
  let F (t : ℝ) := if t ≤ 1 then C^2 * t^(A-1) else C^2 * t^(-B-1)
  have hf : Measurable F :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
  have h := Slope.split_power hf zero_lt_one hp hq (sq_nonneg C) (sq_nonneg C)
    (fun t _ ht => by simp only [F,ite_eq_left ht,le_refl])
    (fun t ht => by simp only [F,ite_eq_right ht.not_ge,le_refl])
  refine ⟨(kernel_meas hm S 1).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall (kernel_nn m S 1))).mpr ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
    (h.trans_lt ENNReal.ofReal_lt_top)
  by_cases hz : z = 0
  · have he : 0 ≤ F 0 := by unfold F; split <;> positivity
    simpa only [hz,kernel,diffWeight,abs_zero,zero_rpow (by linarith : -1-2*S ≠ 0),
      zero_mul] using he
  unfold F
  split
  · next h' => exact kernel_le (abs_pos.mpr hz) (h1 _ h') S
  next h' =>
    rw [show -B=2*(β-S) by unfold B; ring]
    exact kernel_le (abs_pos.mpr hz) (h2 _ (not_le.mp h')) S

end FLRW.Taylor
