import FLRW.Analysis.HIntegral
import FLRW.Embedding
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction
namespace FLRW

def pathBall (d : ℕ) (s r R : ℝ) : Set (ℝ →ᵇ CField d) :=
  {a | ∀ t, HBound s r (a t) R}

variable {d : ℕ} {s r R : ℝ}

lemma isClosed_pathBall : IsClosed (pathBall d s r R) := by
  unfold pathBall
  rw [setOf_forall]
  exact isClosed_iInter (fun t => (isClosed_hBall _ _ _).preimage
    (BoundedContinuousFunction.lipschitz_eval_const t).continuous)

lemma pathBall_nonempty (hr : 0 ≤ R) : Nonempty (pathBall d s r R) :=
  ⟨⟨0, fun y => ⟨inH_zero _ _,(hNorm_zero _ _).trans_le hr⟩⟩⟩

lemma pathBall_bound (hw : CoerciveWeight d s r) {a : Amplitude d}
    (ha : ∀ y, HBound s r (a y) R) : ∀ y, ‖a y‖ ≤ ‖synthesis hw‖ * R := by
  intro y
  have h := (synthesis hw).le_opNorm (coord (ha y).1)
  rw [synthesis_apply,synthesise_coord,norm_coord] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ha y).2 (norm_nonneg _))

def toPathBall (hw : CoerciveWeight d s r) (a : Amplitude d)
    (hc : Continuous a) (ha : ∀ y, HBound s r (a y) R) : pathBall d s r R :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup a hc _ (pathBall_bound hw ha),ha⟩

end FLRW
