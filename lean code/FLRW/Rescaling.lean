import FLRW.Equation
import FLRW.ParameterFacts
import Mathlib.Tactic.Module

noncomputable section
open Real Set Filter Topology MeasureTheory

namespace FLRW

variable {d : ℕ}

def scalePair (a t : ℝ) (u : Data d) : Data d :=
  (T t ^ a • u.1, T t ^ a • (u.2 + (a / T t) • u.1))

@[simp] theorem scalePair_zero (t : ℝ) (u : Data d) : scalePair 0 t u = u := by
  simp [scalePair]

theorem scalePair_add (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : Data d) :
    scalePair a t (scalePair b t u) = scalePair (a+b) t u := by
  ext1
  · simp only [scalePair, smul_smul, Real.rpow_add (T_pos ht)]
  · simp only [scalePair, Real.rpow_add (T_pos ht), add_div]
    module

def scaleEquiv (d : ℕ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : Data d ≃L[ℝ] Data d where
  toFun := scalePair a t
  invFun := scalePair (-a) t
  left_inv u := by rw [scalePair_add _ _ ht, neg_add_cancel, scalePair_zero]
  right_inv u := by rw [scalePair_add _ _ ht, add_neg_cancel, scalePair_zero]
  map_add' u w := by ext1 <;> simp only [scalePair, Prod.fst_add, Prod.snd_add] <;> module
  map_smul' c u := by ext1 <;>
    simp only [scalePair, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module
  continuous_toFun := by unfold scalePair; fun_prop
  continuous_invFun := by unfold scalePair; fun_prop

theorem Tpow_sub_one (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    T t ^ (a - 1) = T t ^ a / T t := by
  rw [Real.rpow_sub (T_pos ht), Real.rpow_one]

theorem hasDerivAt_weight (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => T y ^ a) (T t ^ a * (a / T t)) t := by
  convert hasDerivAt_Tpow a ht using 1
  rw [Tpow_sub_one a ht]
  ring

theorem hasDerivAt_weight' (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => T y ^ a * (a / T y))
      (T t ^ a * (a*(a-1) / T t^2)) t := by
  convert (hasDerivAt_weight a ht).mul ((hasDerivAt_const _ a).div
    (hasDerivAt_T t) (T_pos ht).ne') using 1
  simp only [Pi.div_apply]
  ring

/-- The velocity in the second component is the derivative of the first,
including at the left endpoint. -/
theorem velocity_scalePair {u : Path d} (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hu : HasDerivWithinAt (fun y => (u y).1) (u t).2 forwardTime t) :
    HasDerivWithinAt (fun y => (scalePair a y (u y)).1)
      (scalePair a t (u t)).2 forwardTime t := by
  have hd := (hasDerivAt_weight a ht).hasDerivWithinAt.smul hu
  change HasDerivWithinAt (fun y => T y ^ a • (u y).1)
    (T t ^ a • ((u t).2 + (a / T t) • (u t).1)) forwardTime t
  rw [smul_add, smul_smul]
  exact hd

namespace Model

variable (M : Model d)

@[simp] theorem rescale_zero (u : Data d) : M.rescale 0 u = M.conjugateData u := by
  simp [rescale, conjugateData]

theorem rescale_invert {t : ℝ} (ht : 0 ≤ t) (u : Data d) :
    scalePair (-M.h) t (M.rescale t u) = u := by
  change scalePair _ _ (scalePair M.h t u) = _
  rw [scalePair_add _ _ ht, neg_add_cancel, scalePair_zero]

theorem damping_eq (t : ℝ) : M.damping t = 2 * (M.h / T t) := by
  unfold damping h
  ring

theorem q_eq : M.h * (M.h + 1) - 2 * M.h ^ 2 = M.q := by unfold q; ring

theorem force_scale {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    T t ^ (-M.β) * M.N (T t ^ M.h * x) = T t ^ M.h * M.N x := by
  have hT := T_pos ht
  have hh : 0 < T t ^ M.h := Real.rpow_pos_of_pos hT _
  unfold N
  rw [abs_mul, abs_of_pos hh, Real.mul_rpow hh.le (abs_nonneg _),
    ← Real.rpow_mul hT.le, ← β, Real.rpow_neg hT.le]
  have hβ := (Real.rpow_pos_of_pos hT M.β).ne'
  field_simp

/-- Coefficient cancellation for v = T^h u, with arbitrary values of
u, u_t, u_tt and Δu. The distribution proof uses the same identity on tests. -/
theorem conjugate_residual {t : ℝ} (ht : 0 ≤ t) (g x y z L : ℝ) :
    T t ^ M.h * z + 2 * (T t ^ M.h * (M.h/T t)) * y +
      T t ^ M.h * (M.h*(M.h-1)/T t^2) * x - M.speedSq t * (T t ^ M.h * L) +
      M.potential t * (T t ^ M.h * x) - g * T t ^ (-M.β) * M.N (T t ^ M.h * x) =
    T t ^ M.h * (z + M.damping t * y - M.speedSq t * L + M.m^2*x - g * M.N x) := by
  rw [mul_assoc g (T t ^ (-M.β)), M.force_scale ht, M.damping_eq, potential, q]
  ring

end Model
end FLRW
