import FLRW.Average.Control

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t A : ℝ} {a : Amplitude d}

def primScale (M : Model d) := M.m⁻¹ * M.primitiveConst
def remScale (M : Model d) (P : ℝ) := M.m⁻¹ * (M.primitiveConst*M.p*P+M.primitiveConst)
def meanScale (M : Model d) := |M.κ| * M.p

lemma primScale_pos (M : Model d) : 0 < M.primScale :=
  mul_pos (inv_pos.mpr M.mass) M.primitiveConst_pos

lemma remScale_pos (M : Model d) (hp : 0 < P) : 0 < M.remScale P :=
  mul_pos (inv_pos.mpr M.mass) (add_pos
    (mul_pos (mul_pos M.primitiveConst_pos M.p_pos) hp) M.primitiveConst_pos)

lemma meanScale_pos (M : Model d) : 0 < M.meanScale :=
  mul_pos (abs_pos.mpr M.κ_ne_zero) M.p_pos

lemma timeFactor_le (M : Model d) (hs : 0 < s) (hl : 0 ≤ l) (ht : l ≤ t) :
    |M.timeFactor t| ≤ M.m⁻¹ * exp (-M.ρ s 0*l) := by
  have hm := M.mass
  rw [timeFactor,abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hm).le
  exact Real.exp_le_exp.mpr (by nlinarith [M.ρ_zero_le_one hs])

lemma correction_size (h : M.CriticalControl s P C) (hl : 0 ≤ l) (ht : l ≤ t)
    (hp : M.Peaks L t (a t)) (hb : HBound s 0 (a t) A) :
    ‖M.oscCorrection a t‖ ≤ M.primScale * (L^M.k * exp (-M.ρ s 0*l) * A) := by
  have h0 := hp.nonneg
  have h1 := M.primitiveConst_pos
  have h2 := (norm_le_hNorm hb.1 (h.regular.pos M).le).trans hb.2
  have h3 := (M.prim_norm (M.fastAngle t) hp.amp hp.amp_le).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [oscCorrection,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (M.timeFactor_le (h.regular.pos M) hl ht) h3
    (norm_nonneg _) (mul_nonneg (inv_pos.mpr M.mass).le (exp_pos _).le)).trans_eq
    (by unfold primScale; ring)

lemma remainder_size (h : M.CriticalControl s P C) (hl : 0 ≤ l) (ht : l ≤ t)
    (hL : L ≤ 1) (hp : M.Peaks L t (a t)) (hb : HBound s 0 (a t) A) :
    ‖M.oscRemainder a t‖ ≤ M.remScale P * (L^M.k * exp (-M.ρ s 0*l) * A) := by
  have h0 := hp.nonneg
  have h1 := M.primitiveConst_pos
  have h2 := (norm_le_hNorm hb.1 (h.regular.pos M).le).trans hb.2
  have h3 := (M.prim_norm (M.fastAngle t) hp.amp hp.amp_le).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hg := h.high (hl.trans ht) hb.1 hp
  have h4 : ‖M.rhs t (a t)‖ ≤ P*A := by
    refine ((norm_le_hNorm hg.1 (h.regular.pos M).le).trans hg.2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (hNorm_nonneg _ _ _)
      (M.unit_pow hL h0)).trans hb.2) h.Ppos.le
  have h5 := M.p_pos
  have h6 := (M.primD_norm (M.fastAngle t) hp.amp hp.amp_le _).trans
    (mul_le_mul_of_nonneg_left h4 (by positivity))
  rw [oscRemainder,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (M.timeFactor_le (h.regular.pos M) hl ht)
    ((norm_sub_le _ _).trans (add_le_add h6 h3)) (norm_nonneg _)
    (mul_nonneg (inv_pos.mpr M.mass).le (exp_pos _).le)).trans_eq (by unfold remScale; ring)

end FLRW.Model
