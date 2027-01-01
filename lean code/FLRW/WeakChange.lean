import FLRW.WeakTools
import Mathlib.Tactic.LinearCombination

/-! Change of unknown in the first-order weak system. In the second row we
test with Aψ, then subtract the first row tested with A'ψ. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace FLRW

variable {d : ℕ}

def transformedPair (A B : ℝ → ℝ) (u : Path d) : Path d :=
  fun t => (A t • (u t).1, A t • (u t).2 + B t • (u t).1)

theorem WeakSystem.change {u : Path d} {c D V D' V' A B C : ℝ → ℝ}
    {F F' : ℝ → ℝ → ℝ} (hu : WeakSystem c D V F u)
    (hA : ∀ t > (0:ℝ), ContDiffAt ℝ ∞ A t)
    (hB : ∀ t > (0:ℝ), ContDiffAt ℝ ∞ B t)
    (hAB : ∀ t > (0:ℝ), HasDerivAt A (B t) t)
    (hBC : ∀ t > (0:ℝ), HasDerivAt B (C t) t)
    (hD : ∀ t > (0:ℝ), A t * D t = 2 * B t + D' t * A t)
    (hV : ∀ t > (0:ℝ), A t * V t = C t + D' t * B t + V' t * A t)
    (hF : ∀ t > (0:ℝ), ∀ x, F' t (A t * x) = A t * F t x) :
    WeakSystem c D' V' F' (transformedPair A B u) := by
  obtain ⟨U,G,hU,hG,hFn,hweak⟩ := hu
  refine ⟨fun z => A z.1 * U z,fun z => A z.1 * G z + B z.1 * U z,
    hU.smul hA, (hG.smul hA).add (hU.smul hB), ?_, ?_⟩
  · refine (hFn.continuousOn_mul (time_continuousOn hA)
      (future_open d).isLocallyClosed).congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (ST d)))
      (future_open d).measurableSet] with z hz
    exact (hF _ hz _).symm
  · intro ψ hψ
    obtain ⟨h₁,h₂⟩ := hweak _ (hψ.weight hA)
    have h₃ := (hweak _ (hψ.weight hB)).1
    constructor
    · refine h₁.congr ?_
      intro z hz
      dsimp only
      rw [hψ.dt_weight (z := z) (hAB _ hz), weightTest]
      ring
    · refine (h₂.sub h₃).congr ?_
      intro z hz
      dsimp only
      rw [hψ.dt_weight (z := z) (hAB _ hz), lap_weightTest,
        hψ.dt_weight (z := z) (hBC _ hz), weightTest, weightTest, hF _ hz]
      linear_combination (G z * ψ z) * hD z.1 hz + (U z * ψ z) * hV z.1 hz

theorem Tpow_smooth (a : ℝ) (t : ℝ) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun y => T y ^ a) t := by
  have h : ContDiffAt ℝ ∞ T t := contDiffAt_const.add contDiffAt_id
  exact h.rpow_const_of_ne (T_pos ht.le).ne'

theorem WeakSystem.scale {u : Path d} {c D V D' V' : ℝ → ℝ} {F F' : ℝ → ℝ → ℝ}
    (hu : WeakSystem c D V F u) (a : ℝ)
    (hD : ∀ t > (0:ℝ), D t = 2 * (a / T t) + D' t)
    (hV : ∀ t > (0:ℝ), V t = a*(a-1)/T t^2 + D' t * (a/T t) + V' t)
    (hF : ∀ t > (0:ℝ), ∀ x, F' t (T t ^ a * x) = T t ^ a * F t x) :
    WeakSystem c D' V' F' (fun t => scalePair a t (u t)) := by
  let A := fun t => T t ^ a
  let B := fun t => T t ^ a * (a / T t)
  let C := fun t => T t ^ a * (a * (a-1) / T t ^ 2)
  have he : (fun t => scalePair a t (u t)) = transformedPair A B u := by
    funext t
    simp only [transformedPair, scalePair, A, B, smul_add, smul_smul]
  rw [he]
  refine hu.change (C := C) (Tpow_smooth a) ?_ (fun t ht => hasDerivAt_weight a ht.le)
    (fun t ht => hasDerivAt_weight' a ht.le) ?_ ?_ hF
  · intro t ht
    have h : ContDiffAt ℝ ∞ T t := contDiffAt_const.add contDiffAt_id
    exact (Tpow_smooth a t ht).mul (contDiffAt_const.div h (T_pos ht.le).ne')
  · intro t ht
    rw [hD t ht]
    unfold A B; ring
  · intro t ht
    rw [hV t ht]
    unfold A B C; ring

end FLRW
