import FLRW.Critical.EndData

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {v' : Amplitude d} {n m : ℕ} {J : Set ℝ}

def backCost := M.slabScale E.P E.C * exp 1 * E.Q + 2*E.Q

lemma backCost_pos : 0 < E.backCost :=
  add_pos (mul_pos (mul_pos E.control.slab_pos (exp_pos _)) E.Qpos)
    (mul_pos (by norm_num) E.Qpos)

lemma twice_le : 2*E.Q ≤ E.backCost :=
  le_add_of_nonneg_left (mul_nonneg (mul_nonneg E.control.slab_pos.le (exp_pos _).le) E.Qpos.le)

variable {E}

lemma Truncated.last_low (h : E.Truncated L δ W y I a) (hx : x ∈ I)
    (hxy : x ≤ y) (h1 : y ≤ x+1) :
    ‖a x - M.R x W‖ ≤ E.backCost * δ * L^M.k * exp (-(M.ρ s 0-2*η)*y) := by
  have hi : Icc x y ⊆ I := h.traj.conn.out hx h.last
  have h0 : 0 ≤ x := h.traj.sub hx
  have hs := E.control.slab (h.traj.mono hi ordConnected_Icc) (h.peak.mono hi) h.data.small.1
    h0 (fun t ht => ⟨ht.1,h.high (hi ht) ht.2⟩) (right_mem_Icc.mpr hxy)
    (left_mem_Icc.mpr hxy) (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [h.terminal,M.R_add,sub_add_cancel] at hs
  have hr := M.ρ_pos E.spos E.spos
  have hρ : exp (-M.ρ s 0*x) ≤ exp 1 * exp (-M.ρ s 0*y) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith [M.ρ_zero_le_one E.spos]
  have hL := h.data.level
  have hD := h.data.nonneg
  have hQ := E.Qpos
  have hc := E.control.slab_pos
  apply hs.trans
  calc
    _ ≤ M.slabScale E.P E.C * (L^M.k * (exp 1 * exp (-M.ρ s 0*y)) *
        (E.Q*δ*exp (2*η*y))) := by gcongr
    _ = M.slabScale E.P E.C * exp 1 * E.Q * δ * L^M.k * exp (-(M.ρ s 0-2*η)*y) := by
      rw [show -(M.ρ s 0-2*η)*y = -M.ρ s 0*y+2*η*y by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      unfold backCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hD)
        (by positivity)) (exp_pos _).le

lemma Truncated.adjacent_low (h : E.Truncated L δ W y I a)
    (h' : E.Truncated L δ W t J v') (hx : x ∈ I) (hx' : x ∈ J)
    (hxt : x ≤ t) (hty : t ≤ y) (h1 : y ≤ t+1) :
    ‖a x - v' x‖ ≤ E.backCost * δ * L^M.k * exp (-(M.ρ s 0-3*η)*y) := by
  have hi : Icc x t ⊆ I := (Icc_subset_Icc_right hty).trans (h.traj.conn.out hx h.last)
  have hj : Icc x t ⊆ J := h'.traj.conn.out hx' h'.last
  have ha := h.traj.mono hi ordConnected_Icc
  have hv := h'.traj.mono hj ordConnected_Icc
  have hg := ha.weak_growth hv E.control.critical h.data.small.2.2 (h.peak.mono hi)
    (h'.peak.mono hj) (right_mem_Icc.mpr hxt) (left_mem_Icc.mpr hxt)
  rw [h'.terminal,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxt)] at hg
  have hc := h.last_low (hi (right_mem_Icc.mpr hxt)) hty h1
  have h0 : 0 ≤ x := h.traj.sub hx
  have h2 := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (show t-x ≤ y by linarith) E.pos.le)
  refine (hg.trans (mul_le_mul h2 hc (norm_nonneg _) (exp_pos _).le)).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,show η*y + -(M.ρ s 0-2*η)*y = -(M.ρ s 0-3*η)*y by ring]

end CriticalEstimates
end FLRW.Model
