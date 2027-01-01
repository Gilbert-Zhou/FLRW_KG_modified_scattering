import FLRW.Critical.Incoming
import FLRW.Evolution.Physical

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates

def endCost := E.fwdSum+E.backSum+1

def pairCost (K : ℝ) := 2*E.endCost + 2*K + E.endCost*K^M.k

lemma fwd_le : E.fwdSum+1 ≤ E.endCost := by
  unfold endCost
  linarith [E.backSum_pos]

lemma back_le : E.backSum+1 ≤ E.endCost := by
  unfold endCost
  linarith [E.fwdSum_pos]

lemma end_one : 1 ≤ E.endCost := (le_add_of_nonneg_left E.fwdSum_pos.le).trans E.fwd_le

lemma end_pos : 0 < E.endCost := zero_lt_one.trans_le E.end_one

lemma pair_pos (hk : 1 ≤ K) : 0 < E.pairCost K := by
  have hp := E.end_pos
  have hq := zero_lt_one.trans_le hk
  unfold pairCost
  positivity

lemma end_scale (hk : 1 ≤ K) (hd : 0 ≤ δ) (hr : r ∈ Icc 0 b) :
    E.endCost * δ * (K*δ)^(M.k*(1-r/s)) ≤ E.pairCost K * δ^(1+M.k*(1-r/s)) := by
  have hK := zero_lt_one.trans_le hk
  have h1 := M.loss_pos hr.1 (hr.2.trans_lt E.sub.2)
  have h2 := E.end_pos
  have h3 : M.k*(1-r/s) ≤ M.k :=
    mul_le_of_le_one_right M.k_pos.le (sub_le_self _ (div_nonneg hr.1 E.spos.le))
  have h4 : E.endCost*K^(M.k*(1-r/s)) ≤ E.pairCost K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk h3) h2.le).trans
      (le_add_of_nonneg_left (by positivity))
  rw [Real.mul_rpow hK.le hd,Real.rpow_add_of_nonneg hd zero_le_one h1.le,Real.rpow_one]
  exact (le_of_eq (show E.endCost * δ * (K^(M.k*(1-r/s))*δ^(M.k*(1-r/s))) =
    E.endCost*K^(M.k*(1-r/s))*(δ*δ^(M.k*(1-r/s))) by ring)).trans
    (mul_le_mul_of_nonneg_right h4 (by positivity))

structure Ends (K δ : ℝ) (a : Amplitude d) (W : CField d) : Prop where
  init : HBound b 0 (a 0) (E.endCost * δ)
  final : HBound b 0 W (E.endCost * δ)
  peak : M.PeakOn (K*δ) forwardTime a
  error : ∀ y ≥ (0:ℝ), ∀ r ∈ Icc 0 b, HBound r 0 (a y - M.R y W)
    (E.endCost * δ * (K*δ)^(M.k*(1-r/s)) * exp (-(M.ρ s r - 3*η)*y))

variable {E}

theorem Ends.pair {p : Path d} (h : E.Ends K δ a W) (hk : 1 ≤ K) (hd : 0 ≤ δ)
    (he : M.AmplitudeOf p a) : M.PairBounds s b η (E.pairCost K) δ p a W := by
  refine ⟨h.init.1,h.final.1,?_⟩
  intro y hy
  have hp := h.peak.atTime hy
  rw [← amplitude_disp he hy]
  refine ⟨hp.amp,hp.disp,?_,fun r hr => (h.error y hy r hr).mono
    (mul_le_mul_of_nonneg_right (E.end_scale hk hd hr) (exp_pos _).le)⟩
  have hK := zero_lt_one.trans_le hk
  have hc := mul_nonneg (mul_nonneg E.end_pos.le (Real.rpow_nonneg hK.le M.k)) hd
  unfold pairCost
  linarith only [h.init.2,h.final.2,hp.amp_le,hp.disp_le,hc]

theorem Outgoing.ends (h : E.Outgoing (K*δ) δ a W) : E.Ends K δ a W := by
  have hd := h.path.nonneg
  have hi := ((h.path.traj.mem h.path.zero).weaken E.sub.2.le le_rfl).mono h.path.init
  refine ⟨hi.mono (le_mul_of_one_le_left hd E.end_one),
    h.bound.mono (mul_le_mul_of_nonneg_right E.fwd_le hd),h.path.peak,?_⟩
  intro y hy r hr
  have ht := (h.tail y hy y ⟨hy,le_rfl⟩ r hr).neg
  rw [sub_self,M.R_zero,neg_sub] at ht
  have hn := h.path.level
  have hf := E.fwdSum_pos
  have hg := E.end_pos
  have h1 : E.fwdSum ≤ E.endCost := by linarith [E.fwd_le]
  exact ht.mono (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd)
    (rpow_nonneg hn _)) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [E.pos]) hy)) (exp_pos _).le (by positivity))

theorem Incoming.ends (h : E.Incoming (K*δ) δ a W) : E.Ends K δ a W := by
  have hd := h.data.nonneg
  have hi := (h.data.bound.1.weaken E.sub.2.le le_rfl).mono h.data.bound.2
  refine ⟨?_,hi.mono (le_mul_of_one_le_left hd E.end_one),h.peak,?_⟩
  · have hr : b ∈ Icc 0 b := ⟨E.bpos.le,le_rfl⟩
    have h0 := ((h.error 0 le_rfl b hr).mono (h.data.tail_simple hr le_rfl))
    rw [M.R_zero] at h0
    have h1 := h0.add hi
    rw [sub_add_cancel] at h1
    exact h1.mono (by linarith [mul_le_mul_of_nonneg_right E.back_le hd])
  · intro y hy r hr
    have h1 : E.backSum ≤ E.endCost := by linarith [E.back_le]
    exact (h.error y hy r hr).mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hd) (rpow_nonneg h.data.level _)) (exp_pos _).le)

end CriticalEstimates
end FLRW.Model
