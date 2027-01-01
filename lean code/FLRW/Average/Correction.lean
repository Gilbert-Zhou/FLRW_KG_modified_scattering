import FLRW.Average.Chain
import FLRW.Evolution.Deriv

/-! The oscillatory correction and the exact product rule in L². -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {s L t : ℝ} {a : Amplitude d} {I : Set ℝ}
  {u v : CField d}

def fastAngle (t : ℝ) := M.m * time t
def timeFactor (t : ℝ) := M.m⁻¹ * exp (-t)
def oscCorrection (a : Amplitude d) (t : ℝ) :=
  M.timeFactor t • M.primitiveField (M.fastAngle t) (a t)

def oscRemainder (a : Amplitude d) (t : ℝ) :=
  M.timeFactor t • (M.derivativeField (M.fastAngle t) (a t) (M.rhs t (a t)) -
    M.primitiveField (M.fastAngle t) (a t))

lemma fastAngle_deriv (t : ℝ) : HasDerivAt M.fastAngle (M.m*exp t) t :=
  (hasDerivAt_time t).const_mul M.m

lemma timeFactor_deriv (t : ℝ) : HasDerivAt M.timeFactor (-M.timeFactor t) t := by
  simpa only [timeFactor,Pi.neg_apply,mul_neg,mul_one] using! ((hasDerivAt_id' t).neg.exp.const_mul M.m⁻¹)

lemma timeFactor_mul (t : ℝ) : M.timeFactor t * (M.m*exp t) = 1 := by
  rw [timeFactor,exp_neg,mul_mul_mul_comm,inv_mul_cancel₀ M.mass.ne',
    inv_mul_cancel₀ (exp_pos t).ne',one_mul]

theorem oscCorrection_cont (ha : ContinuousOn a I)
    (hb : ∀ t ∈ I, Bounded (a t) ∧ supNorm (a t) ≤ L) :
    ContinuousOn (M.oscCorrection a) I := by
  have hc : Continuous M.timeFactor := continuous_iff_continuousAt.mpr
    (fun y => (M.timeFactor_deriv y).continuousAt)
  apply hc.continuousOn.smul
  intro y hy
  have h1 := M.primitive_tangent (hb y hy).1
    (show Bounded (0 : CField d) by simpa only [zero_smul] using (hb y hy).1.smul 0) (M.fastAngle_deriv y)
  simp only [smul_zero,add_zero] at h1
  have h2 := h1.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := I))
  have h3 := (tendsto_iff_norm_sub_tendsto_zero.mp (ha _ hy)).const_mul
    (M.primitiveConst*M.p*L^M.k)
  rw [mul_zero] at h3
  have h4 : Tendsto (fun t => M.primitiveField (M.fastAngle t) (a t) -
      M.primitiveField (M.fastAngle t) (a y)) (𝓝[I] y) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact M.prim_lipschitz _ (hb _ ht).1 (hb _ ht).2 (hb _ hy).1 (hb _ hy).2
  simpa only [sub_add_cancel,zero_add,ContinuousWithinAt] using h4.add h2

theorem oscCorrection_deriv (ha : M.Trajectory s 0 I a)
    (hb : ∀ t ∈ I, Bounded (a t) ∧ supNorm (a t) ≤ L) (ht : t ∈ interior I) :
    HasDerivAt (M.oscCorrection a)
      (M.fastField (M.fastAngle t) (a t)-M.meanField (a t)+M.oscRemainder a t) t := by
  have hs := ((ha.rhs_limit (interior_subset ht)).atLimit.bounded ha.regular.1).1
  have hi := mem_interior_iff_mem_nhds.mp ht
  have h := M.primitive_deriv (ha.deriv ht) hs (Eventually.mono hi hb) (M.fastAngle_deriv t)
  have hd := (M.timeFactor_deriv t).smul h
  unfold primitiveSlope at hd
  rw [smul_add,smul_smul,M.timeFactor_mul,one_smul,neg_smul] at hd
  convert hd using 1 <;> try rfl
  rw [oscRemainder,smul_sub]
  abel

end FLRW.Model
