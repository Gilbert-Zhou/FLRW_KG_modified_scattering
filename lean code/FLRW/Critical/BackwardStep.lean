import FLRW.Critical.LastStep

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {v' : Amplitude d} {n m : ℕ} {J : Set ℝ}

def backSum := geomConst (M.margin s b)*E.backCost

lemma backSum_pos : 0 < E.backSum :=
  mul_pos (geomConst_pos E.rate.margin_pos) E.backCost_pos

def tailSize (L δ r x : ℝ) :=
  E.backSum * δ * L^(M.k*(1-r/s)) * exp (-(M.ρ s r-3*η)*x)

variable {E}

lemma EndData.tail_nonneg (h : E.EndData L δ W) (r x : ℝ) : 0 ≤ E.tailSize L δ r x :=
  mul_nonneg (mul_nonneg (mul_nonneg E.backSum_pos.le h.nonneg) (rpow_nonneg h.level _))
    (exp_pos _).le

lemma EndData.tail_anti (h : E.EndData L δ W) (hr : r ≤ b) (hxy : x ≤ y) :
    E.tailSize L δ r y ≤ E.tailSize L δ r x :=
  geom_decreasing (E.rate.margin_pos.le.trans (E.rate.margin_le E.spos hr))
    (mul_nonneg (mul_nonneg E.backSum_pos.le h.nonneg) (rpow_nonneg h.level _)) hxy

lemma EndData.tail_simple (h : E.EndData L δ W) (hr : r ∈ Icc 0 b) (hx : 0 ≤ x) :
    E.tailSize L δ r x ≤ E.backSum*δ := by
  refine (h.tail_anti hr.2 hx).trans ?_
  rw [tailSize,mul_zero,exp_zero,mul_one]
  exact mul_le_of_le_one_right (mul_nonneg E.backSum_pos.le h.nonneg)
    (rpow_le_one h.level h.small.1 (M.loss_pos hr.1 (hr.2.trans_lt E.sub.2)).le)

lemma Truncated.step (h : E.Truncated L δ W y I a) (hx : x ∈ I) (hxy : x ≤ y)
    (hr : r ∈ Icc 0 b) (hu : HBound s 0 u (E.Q*δ*exp (2*η*y)))
    (hl : ‖a x-u‖ ≤ E.backCost*δ*L^M.k*exp (-(M.ρ s 0-3*η)*y)) :
    HBound r 0 (a x-u) (E.tailSize L δ r y - E.tailSize L δ r (y+1)) := by
  have hy : 0 ≤ y := h.traj.sub h.last
  have hD := h.data.nonneg
  have hb := E.backCost_pos
  have hL := h.data.level
  have hg : HBound s 0 (a x-u) (E.backCost*δ*exp (3*η*y)) := by
    refine ((h.high hx hxy).sub hu).mono ?_
    rw [← add_mul,← add_mul,← two_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right E.twice_le hD)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [E.pos]) hy))
        (exp_pos _).le (by positivity)
  refine (M.step_interp hr.1 (hr.2.trans_lt E.sub.2) (by positivity) hL hg hl).mono ?_
  have hh := geom_step E.rate.margin_pos (E.rate.margin_le E.spos hr.2)
    (show 0 ≤ E.backCost*δ*L^(M.k*(1-r/s)) by positivity) y
  simpa only [tailSize,backSum,mul_assoc] using hh

lemma Truncated.last_step (h : E.Truncated L δ W y I a) (hx : x ∈ I)
    (hxy : x ≤ y) (h1 : y ≤ x+1) (hr : r ∈ Icc 0 b) :
    HBound r 0 (a x-M.R x W) (E.tailSize L δ r y - E.tailSize L δ r (y+1)) := by
  have h0 : 0 ≤ x := h.traj.sub hx
  have hy := h0.trans hxy
  have hd := h.data.nonneg
  have hq := E.Qpos
  have hl := h.data.level
  have hc := E.backCost_pos
  apply h.step hx hxy hr
  · exact (h.data.high h0).mono (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by nlinarith [E.pos])) (by positivity))
  exact (h.last_low hx hxy h1).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [E.pos]) hy)) (by positivity))

lemma Truncated.adjacent (h : E.Truncated L δ W y I a) (h' : E.Truncated L δ W t J v')
    (hx : x ∈ I) (hx' : x ∈ J) (hxt : x ≤ t) (hty : t ≤ y) (h1 : y ≤ t+1)
    (hr : r ∈ Icc 0 b) :
    HBound r 0 (a x-v' x) (E.tailSize L δ r y - E.tailSize L δ r (y+1)) := by
  refine h.step hx (hxt.trans hty) hr ((h'.high hx' hxt).mono ?_)
    (h.adjacent_low h' hx hx' hxt hty h1)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hty
    (by linarith [E.pos]))) (mul_nonneg E.Qpos.le h.data.nonneg)

end CriticalEstimates
end FLRW.Model
