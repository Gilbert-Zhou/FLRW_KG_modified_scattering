import FLRW.Average.Sizes

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x A : ℝ} {a : Amplitude d} {I : Set ℝ}

def slabDiff (M : Model d) (a : Amplitude d) (x t : ℝ) :=
  (a t-M.R (t-x) (a x))-M.oscCorrection a t

def slabSlope (M : Model d) (a : Amplitude d) (x t : ℝ) :=
  (M.rhs t (a t)-M.fastField (M.fastAngle t) (a t)-M.oscRemainder a t) +
    (M.meanField (a t) - M.meanField (M.R (t-x) (a x)))

def slopeScale (M : Model d) (P C : ℝ) := C+M.remScale P+M.meanScale*M.primScale

lemma PeakOn.amp (h : M.PeakOn L I a) : ∀ t ∈ I, Bounded (a t) ∧ supNorm (a t) ≤ L :=
  fun _ ht => ⟨(h.atTime ht).amp,(h.atTime ht).amp_le⟩

lemma slab_cont (ha : M.Trajectory s 0 I a) (h : M.PeakOn L I a) (hx : x ∈ I) :
    ContinuousOn (M.slabDiff a x) I := by
  have hc : Continuous (fun t => M.R (t-x) (a x)) := by
    have h' := (M.R_continuous (h.atTime hx).amp).comp (continuous_id.sub (continuous_const (y := x)))
    exact h'
  exact (ha.continuous.sub hc.continuousOn).sub (M.oscCorrection_cont ha.continuous h.amp)

lemma slab_deriv (ha : M.Trajectory s 0 I a) (h : M.PeakOn L I a) (hx : x ∈ I)
    (ht : t ∈ interior I) : HasDerivAt (M.slabDiff a x) (M.slabSlope a x t) t := by
  have hd : HasDerivAt (fun y => M.R (y-x) (a x)) (M.meanField (M.R (t-x) (a x))) t := by
    simpa only [one_smul,Function.comp_def] using
      (M.R_deriv (h.atTime hx).amp (t-x)).scomp t ((hasDerivAt_id' t).sub_const x)
  have hc := M.oscCorrection_deriv ha h.amp ht
  convert ((ha.deriv ht).sub hd).sub hc using 1 <;> try rfl
  unfold slabSlope
  abel

lemma slab_recover (M : Model d) (a : Amplitude d) (x t : ℝ) :
    ‖a t-M.R (t-x) (a x)‖ ≤ ‖M.slabDiff a x t‖ + ‖M.oscCorrection a t‖ := by
  refine le_trans ?_ (norm_add_le _ _)
  rw [slabDiff,sub_add_cancel]

lemma slab_slope_le (h : M.CriticalControl s P C) (hl : 0 ≤ l) (ht : l ≤ t)
    (hL : L ≤ 1) (hp : M.Peaks L t (a t)) (hx : M.Peaks L x (a x))
    (hb : HBound s 0 (a t) A) :
    ‖M.slabSlope a x t‖ ≤ M.meanScale * ‖M.slabDiff a x t‖ +
      M.slopeScale P C * (L^M.k * exp (-M.ρ s 0*l) * A) := by
  let D := L^M.k * exp (-M.ρ s 0*l) * A
  have h0 := hp.nonneg
  have h1 := h.Cpos
  have h2 := h.regular.pos M
  have hρ := M.ρ_pos h2 h2
  have h3 : ‖M.rhs t (a t)-M.fastField (M.fastAngle t) (a t)‖ ≤ C * D := by
    refine (h.defect (hl.trans ht) hb.1 hp).trans ?_
    unfold D
    rw [← mul_assoc,← mul_assoc]
    have hn := hNorm_nonneg s 0 (a t)
    have hA := hb.2
    have hi := hb.nonneg
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hρ.le))
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hA hn (by positivity)
  have h4 := remainder_size h hl ht hL hp hb
  have h5 := correction_size h hl ht hp hb
  have h6 := M.mean_lipschitz hp.amp hp.amp_le ((M.R_bounded (t-x) (a x)).mpr hx.amp)
    (by rw [M.R_supNorm]; exact hx.amp_le)
  have h7 := h6.trans (mul_le_mul
    (mul_le_of_le_one_right M.meanScale_pos.le (M.unit_pow hL h0))
    ((M.slab_recover a x t).trans (add_le_add le_rfl h5)) (norm_nonneg _) M.meanScale_pos.le)
  unfold slabSlope
  refine ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h3 h4)) h7)).trans_eq ?_
  unfold slopeScale meanScale D
  ring

end FLRW.Model
