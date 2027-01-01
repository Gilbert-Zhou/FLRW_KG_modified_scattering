import FLRW.Critical.Forward

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z : ℝ}
namespace CriticalEstimates

variable {E}

lemma Forward.low (h : E.Forward L δ I a) (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≤ y) (hy' : y ≤ x+1) (hz : z ∈ Icc 0 x) :
    ‖M.R (z-y) (a y)-M.R (z-x) (a x)‖ ≤
      E.fwdCost * δ * L^M.k * exp (-(M.ρ s 0-2*η)*x) := by
  have h1 : |z-y| ≤ x+1 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.1,hz.2]⟩
  have h2 := h.peak.atTime hx
  have h3 := h.peak.atTime hy
  have h4 := E.shear h1 h3.amp h3.amp_le ((M.R_bounded (y-x) _).mpr h2.amp)
    (by rw [M.R_supNorm]; exact h2.amp_le) h.small.1
  rw [M.R_add,show z-y+(y-x) = z-x by ring] at h4
  have hp := E.Qpos
  have hl := h.level
  have hd := h.nonneg
  refine (h4.trans (mul_le_mul_of_nonneg_left (h.local_error hx hy hxy hy') (by positivity))).trans ?_
  calc
    _ = M.slabScale E.P E.C * E.unitCost * δ * L^M.k * exp (-(M.ρ s 0-2*η)*x) := by
      have he : exp (η*(x+1))*exp (-M.ρ s 0*x)*exp (η*(x+1)) =
          exp (2*η)*exp (-(M.ρ s 0-2*η)*x) := by
        rw [← exp_add,← exp_add,← exp_add]; congr 1; ring
      rw [unitCost]
      linear_combination M.slabScale E.P E.C * E.Q * δ * L^M.k * he
    _ ≤ _ := by
      have hu := E.unitCost_pos
      unfold fwdCost
      gcongr
      linarith

lemma Forward.increment (h : E.Forward L δ I a) (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≤ y) (hy' : y ≤ x+1) (hz : z ∈ Icc 0 x) (hr : r ∈ Icc 0 b) :
    HBound r 0 (M.R (z-y) (a y)-M.R (z-x) (a x))
      (E.fwdCost * δ * L^(M.k*(1-r/s)) * exp (-(M.ρ s r-2*η)*x)) := by
  apply M.step_interp hr.1 (hr.2.trans_lt E.sub.2)
    (mul_nonneg E.fwdCost_pos.le h.nonneg) h.level _ (h.low hx hy hxy hy' hz)
  have h1 := h.rotated hy hy' (show z ∈ Icc 0 y from ⟨hz.1,hz.2.trans hxy⟩)
  have h2 := h.rotated hx (show x ≤ x+1 by linarith) hz
  refine (h1.sub h2).mono ?_
  have h3 := E.control.slab_pos
  have h4 := E.unitCost_pos
  have h5 := h.nonneg
  unfold fwdCost
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg h3.le h4.le) h5)
    (exp_pos (2*η*x)).le]

theorem Forward.telescope (h : E.Forward L δ I a) (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≤ y) (hz : z ∈ Icc 0 x) (hr : r ∈ Icc 0 b) :
    HBound r 0 (M.R (z-y) (a y)-M.R (z-x) (a x))
      (E.fwdSum * δ * L^(M.k*(1-r/s)) * exp (-(M.ρ s r-2*η)*x)) := by
  have hl := h.level
  have hd := h.nonneg
  have hp := E.fwdCost_pos
  have hi : Icc x y ⊆ I := h.traj.conn.out hx hy
  unfold fwdSum
  rw [mul_assoc (geomConst _) E.fwdCost δ,mul_assoc (geomConst _) (E.fwdCost*δ)]
  apply geom_telescope (f := fun t => M.R (z-t) (a t)) E.rate.margin_pos
    (E.rate.margin_le_two E.spos hr.2) (by positivity) hxy
  intro t u ht htu hu ht'
  exact h.increment (hi ⟨ht,htu.trans hu⟩) (hi ⟨ht.trans htu,hu⟩) htu ht' ⟨hz.1,hz.2.trans ht⟩ hr

end CriticalEstimates
end FLRW.Model
