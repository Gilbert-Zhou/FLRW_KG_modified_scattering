import FLRW.Average.Slab
import FLRW.Evolution.Deriv

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

open MeasureTheory

theorem Trajectory.high_growth (ha : M.Trajectory s r I a)
    (hg : ∀ t ∈ I, hNorm s r (M.rhs t (a t)) ≤ η * hNorm s r (a t))
    (hx : x ∈ I) (hy : y ∈ I) :
    hNorm s r (a y) ≤ exp (η*|y-x|) * hNorm s r (a x) := by
  let w := coerciveWeight_of_pos (d := d) (ha.regular.pos M) r
  have hh := ha.coord_primitive w
  let g := fun t => hCoord w (M.rhs t (a t))
  have hc : ContinuousOn g I := fun _ ht => (ha.rhs_limit ht).coord_limit w
  have hd (t : ℝ) (ht : t ∈ interior I) :
      HasDerivAt (fun z => hCoord w (a z)) (g t) t := by
    have hm := mem_interior_iff_mem_nhds.mp ht
    have hi := interior_subset ht
    have hp := intervalIntegral.integral_hasDerivAt_right (hh.integ hi hi)
      ⟨_,hm,hc.aestronglyMeasurable ha.conn.measurableSet⟩ (hc.continuousAt hm)
    apply (hp.const_add (hCoord w (a t))).congr_of_eventuallyEq
    filter_upwards [hm] with z hz
    rw [hh.eqn hi hz,add_sub_cancel]
  have hn (t : ℝ) (ht : t ∈ interior I) : ‖g t‖ ≤ η * ‖hCoord w (a t)‖ := by
    have hi := interior_subset ht
    unfold g
    rw [hCoord_norm _ (ha.rhs_limit hi).atLimit,hCoord_norm _ (ha.mem hi)]
    exact hg t hi
  simpa only [hCoord_norm w (ha.mem hx),hCoord_norm w (ha.mem hy)] using
    two_sided_growth ha.conn hh.cont hd hn hx hy

lemma CriticalControl.growth (h : M.CriticalControl s P C) (ha : M.Trajectory s 0 I a)
    (hp : M.PeakOn L I a) (hη : P*L^M.k ≤ η) (hx : x ∈ I) (hy : y ∈ I) :
    hNorm s 0 (a y) ≤ exp (η*|y-x|) * hNorm s 0 (a x) :=
  ha.high_growth (fun _ ht =>
    (h.high (ha.sub ht) (ha.mem ht) (hp.atTime ht)).2.trans
      (mul_le_mul_of_nonneg_right hη (hNorm_nonneg _ _ _))) hx hy

theorem Trajectory.weak_growth {b' : ℝ} {f : Amplitude d}
    (ha : M.Trajectory s r I a) (hf : M.Trajectory b' 0 I f)
    (hp : M.p = M.pc) (hη : M.lipFactor * L^M.k ≤ η)
    (hu : M.PeakOn L I a) (hv : M.PeakOn L I f) (hx : x ∈ I) (hy : y ∈ I) :
    ‖a y - f y‖ ≤ exp (η*|y-x|)*‖a x - f x‖ := by
  refine two_sided_growth (a := fun t => a t - f t) (K := η) ha.conn (ha.continuous.sub hf.continuous)
    (g := fun t => M.rhs t (a t) - M.rhs t (f t))
    (fun _ ht => (ha.deriv ht).sub (hf.deriv ht)) ?_ hx hy
  intro t ht
  have hi := interior_subset ht
  have u := hu.atTime hi
  have v := hv.atTime hi
  have h := M.rhs_lipschitz (ha.sub hi) ((ha.mem hi).half (ha.regular.half M))
    ((hf.mem hi).half (hf.regular.half M)) u.disp u.disp_le v.disp v.disp_le
  rw [fade,M.β_eq_one_iff.mpr hp,sub_self,zero_mul,exp_zero,one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))

end FLRW.Model
