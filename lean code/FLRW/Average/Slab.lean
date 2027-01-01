import FLRW.Average.Difference

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

def slabScale (M : Model d) (P C : ℝ) :=
  exp (M.meanScale+1)*(M.primScale+M.slopeScale P C)+M.primScale

lemma CriticalControl.slope_pos (h : M.CriticalControl s P C) : 0 < M.slopeScale P C :=
  add_pos (add_pos h.Cpos (M.remScale_pos h.Ppos)) (mul_pos M.meanScale_pos M.primScale_pos)

lemma CriticalControl.slab_pos (h : M.CriticalControl s P C) : 0 < M.slabScale P C :=
  add_pos (mul_pos (exp_pos _) (add_pos M.primScale_pos h.slope_pos)) M.primScale_pos

theorem CriticalControl.slab (h : M.CriticalControl s P C) (ha : M.Trajectory s 0 I a)
    (hi : M.PeakOn L I a) (hL : L ≤ 1) (hl : 0 ≤ l)
    (hb : ∀ t ∈ I, l ≤ t ∧ HBound s 0 (a t) A)
    (hx : x ∈ I) (hy : y ∈ I) (hxy : |y-x| ≤ 1) :
    ‖a y-M.R (y-x) (a x)‖ ≤ M.slabScale P C * (L^M.k * exp (-M.ρ s 0*l)*A) := by
  let D := L^M.k * exp (-M.ρ s 0*l)*A
  have hp := (hi.atTime hx).nonneg
  have hA := (hb x hx).2.nonneg
  have hd : 0 ≤ D := by unfold D; positivity
  have hg := perturbed_growth ha.conn M.meanScale_pos.le (mul_nonneg h.slope_pos.le hd)
    (slab_cont ha hi hx) (g := M.slabSlope a x) (fun _ ht => slab_deriv ha hi hx ht)
    (fun t ht => slab_slope_le h hl (hb t (interior_subset ht)).1 hL
      (hi.atTime (interior_subset ht)) (hi.atTime hx) (hb t (interior_subset ht)).2) hx hy hxy
  have hc (z : ℝ) (hz : z ∈ I) : ‖M.oscCorrection a z‖ ≤ M.primScale * D :=
    correction_size h hl (hb z hz).1 (hi.atTime hz) (hb z hz).2
  have hi' : ‖M.slabDiff a x x‖ ≤ M.primScale * D := by
    simpa only [slabDiff,sub_self,M.R_zero,zero_sub,norm_neg] using hc x hx
  refine ((M.slab_recover a x y).trans (add_le_add (hg.trans
    (mul_le_mul_of_nonneg_left (add_le_add hi' le_rfl) (exp_pos _).le)) (hc y hy))).trans_eq ?_
  unfold slabScale D
  ring

end FLRW.Model
