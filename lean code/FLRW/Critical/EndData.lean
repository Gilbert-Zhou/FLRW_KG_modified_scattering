import FLRW.Critical.Small

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates

def freePeak := embeddingConst d b + M.obsCost b * E.Q

lemma freePeak_nonneg : 0 ≤ E.freePeak :=
  add_nonneg (embeddingConst_nonneg _ _) (mul_nonneg (M.obsCost_nonneg _) E.Qpos.le)

structure EndData (L δ : ℝ) (W : CField d) : Prop where
  bound : HBound s 0 W δ
  sup : supNorm W ≤ L
  small : E.small L

structure Truncated (L δ : ℝ) (W : CField d) (y : ℝ) (I : Set ℝ) (a : Amplitude d) : Prop where
  data : E.EndData L δ W
  traj : M.Trajectory s 0 I a
  peak : M.PeakOn L I a
  last : y ∈ I
  terminal : a y = M.R y W

variable {E}

lemma Sizing.endData (h : E.Sizing K ε) (hδ : δ ≤ ε) (hu : HBound s 0 W δ) :
    E.EndData (K*δ) δ W :=
  ⟨hu,(h.initial hδ hu).2.1,h.atSize ⟨hu.nonneg,hδ⟩⟩

lemma EndData.nonneg (h : E.EndData L δ W) : 0 ≤ δ := h.bound.nonneg
lemma EndData.level (h : E.EndData L δ W) : 0 ≤ L := (supNorm_nonneg _).trans h.sup

lemma EndData.high (h : E.EndData L δ W) (hy : 0 ≤ y) :
    HBound s 0 (M.R y W) (E.Q*δ*exp (η*y)) := by
  have hh := (h.bound.1.bounded E.regular.1).1
  have hp := E.Qpos
  refine (E.rotation (abs_of_nonneg hy).le hh h.sup h.small.1 h.bound.1).mono ?_
  exact (mul_le_mul_of_nonneg_left h.bound.2 (by positivity :
    0 ≤ E.Q*exp (η*y))).trans_eq (by ring)

lemma EndData.peaks (h : E.EndData L δ W) (hy : 0 ≤ y) :
    M.Peaks (E.freePeak*δ) y (M.R y W) := by
  have hi := (((h.bound.1.weaken E.sub.2.le le_rfl).mono h.bound.2).sup E.sub.1).2
  refine (peaks_linear (L := embeddingConst d b * δ) E.regular E.sub E.rate hy (mul_nonneg E.Qpos.le h.nonneg)
    (h.high hy) (by rw [M.R_supNorm]; exact hi)).mono ?_
  unfold freePeak
  exact le_of_eq (by ring)

lemma Truncated.high (h : E.Truncated L δ W y I a) (hx : x ∈ I) (hxy : x ≤ y) :
    HBound s 0 (a x) (E.Q*δ*exp (2*η*y)) := by
  have hx' : 0 ≤ x := h.traj.sub hx
  have hy : 0 ≤ y := h.traj.sub h.last
  have h1 := E.control.growth h.traj h.peak h.data.small.2.1 h.last hx
  rw [h.terminal,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)] at h1
  have h2 := (h.data.high hy).2
  have h3 : exp (η*(y-x)) ≤ exp (η*y) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ hx') E.pos.le)
  refine ⟨h.traj.mem hx,h1.trans ((mul_le_mul h3 h2 (hNorm_nonneg _ _ _) (exp_pos _).le).trans_eq ?_)⟩
  rw [mul_left_comm,← exp_add,show η*y+η*y=2*η*y by ring]

lemma Truncated.mono {J : Set ℝ} (h : E.Truncated L δ W y I a) (hj : J ⊆ I)
    (hc : OrdConnected J) (hy : y ∈ J) : E.Truncated L δ W y J a :=
  ⟨h.data,h.traj.mono hj hc,h.peak.mono hj,hy,h.terminal⟩

end CriticalEstimates
end FLRW.Model
