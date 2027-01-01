import FLRW.Critical.Estimates

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z : ℝ}
namespace CriticalEstimates

def unitCost := E.Q * exp (2*η)

def fwdCost := (M.slabScale E.P E.C + 2) * E.unitCost

def fwdSum := geomConst (M.margin s b)*E.fwdCost

lemma unitCost_pos : 0 < E.unitCost := mul_pos E.Qpos (exp_pos _)

lemma fwdCost_pos : 0 < E.fwdCost :=
  mul_pos (add_pos E.control.slab_pos (by norm_num)) E.unitCost_pos

lemma fwdSum_pos : 0 < E.fwdSum := mul_pos (geomConst_pos E.rate.margin_pos) E.fwdCost_pos

structure Forward (L δ : ℝ) (I : Set ℝ) (a : Amplitude d) : Prop where
  small : E.small L
  traj : M.Trajectory s 0 I a
  zero : (0:ℝ) ∈ I
  peak : M.PeakOn L I a
  init : hNorm s 0 (a 0) ≤ δ

variable {E}

lemma Forward.nonneg (h : E.Forward L δ I a) : 0 ≤ δ :=
  (hNorm_nonneg _ _ _).trans h.init

lemma Forward.level (h : E.Forward L δ I a) : 0 ≤ L :=
  (h.peak.atTime h.zero).nonneg

lemma Forward.high (h : E.Forward L δ I a) (ht : t ∈ I) :
    HBound s 0 (a t) (δ * exp (η*t)) := by
  have h1 := E.control.growth h.traj h.peak h.small.2.1 h.zero ht
  rw [sub_zero,abs_of_nonneg (show 0 ≤ t from h.traj.sub ht),mul_comm] at h1
  exact ⟨h.traj.mem ht,h1.trans (mul_le_mul_of_nonneg_right h.init (exp_pos _).le)⟩

lemma Forward.onSegment (h : E.Forward L δ I a) (ht : t ∈ I) (hy : t ≤ x+1) :
    HBound s 0 (a t) (δ * exp (η*(x+1))) :=
  (h.high ht).mono (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy E.pos.le)) h.nonneg)

lemma Forward.rotated (h : E.Forward L δ I a) (ht : t ∈ I) (hy : t ≤ x+1)
    (hz : z ∈ Icc 0 t) :
    HBound s 0 (M.R (z-t) (a t)) (E.unitCost * δ * exp (2*η*x)) := by
  have h1 : |z-t| ≤ x+1 := (abs_le.mpr (show -t ≤ z-t ∧ z-t ≤ t from by
    constructor <;> linarith [hz.1,hz.2])).trans hy
  have hp := h.peak.atTime ht
  have hq := E.Qpos
  refine (E.rotation h1 hp.amp hp.amp_le h.small.1 (h.traj.mem ht)).mono ?_
  refine (mul_le_mul_of_nonneg_left (h.onSegment ht hy).2
    (show 0 ≤ E.Q * exp (η*(x+1)) by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add,unitCost,
    show η*(x+1)+η*(x+1) = 2*η+2*η*x by ring,Real.exp_add]
  ring

lemma Forward.local_error (h : E.Forward L δ I a) (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x ≤ y) (hy' : y ≤ x+1) :
    ‖a y - M.R (y-x) (a x)‖ ≤
      M.slabScale E.P E.C * (L^M.k*exp (-M.ρ s 0*x)*(δ*exp (η*(x+1)))) := by
  have hi : Icc x y ⊆ I := h.traj.conn.out hx hy
  exact E.control.slab (h.traj.mono hi ordConnected_Icc) (h.peak.mono hi) h.small.1
    (h.traj.sub hx) (fun t ht => ⟨ht.1,h.onSegment (hi ht) (ht.2.trans hy')⟩)
    (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) (abs_le.mpr ⟨by linarith,by linarith⟩)

end CriticalEstimates
end FLRW.Model
