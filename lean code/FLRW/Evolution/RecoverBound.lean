import FLRW.Evolution.Physical
import FLRW.Analysis.Near

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {s t B : ℝ} {D : Data d} {a b : Amplitude d}

lemma dataNorm_smul (h : InData s D) (c : ℝ) :
    dataNorm s (c • D) = |c| * dataNorm s D := by
  simp only [dataNorm,Prod.smul_fst,Prod.smul_snd,map_smul,hNorm_real_smul h.1,
    hNorm_real_smul h.2,mul_add]

namespace Model
variable (M : Model d)

theorem unscale_estimate (ht : 0 ≤ t) (h : InData s D) :
    dataNorm s (scalePair (-M.h) t D) ≤ (1+|M.h|) * dataNorm s D := by
  have heq : scalePair (-M.h) t D = T t^(-M.h) • scalePair (-M.h / T t) 0 D := by
    simp only [scalePair,T_zero,Real.one_rpow,one_smul,div_one,Prod.smul_mk]
  rw [heq,dataNorm_smul (h.initialScale _),abs_of_pos (Real.rpow_pos_of_pos (T_pos ht) _)]
  refine (mul_le_of_le_one_left (dataNorm_nonneg _ _)
    (rpow_le_one_of_one_le_of_nonpos (one_le_T ht) (neg_nonpos.mpr M.h_pos.le))).trans ?_
  refine (dataNorm_initialScale h _).trans (mul_le_mul_of_nonneg_right ?_
    (dataNorm_nonneg _ _))
  rw [abs_div,abs_neg,abs_of_pos (T_pos ht)]
  exact add_le_add le_rfl (div_le_self (abs_nonneg _) (one_le_T ht))

theorem recover_dist (ht : t ∈ Icc (0:ℝ) B) (hs : 1/2 ≤ s)
    (ha : InH s 0 (a (ell t))) (hb : InH s 0 (b (ell t))) :
    dataNorm s (M.recoverPath a t - M.recoverPath b t) ≤
      (1+|M.h|) * M.forwardBound B * hNorm s 0 (a (ell t) - b (ell t)) := by
  have h := (M.linearData_spec ht.1 (ha.mono hs le_rfl)).sub
    (M.linearData_spec ht.1 (hb.mono hs le_rfl))
  have he : M.recoverPath a t - M.recoverPath b t =
      scalePair (-M.h) t (M.linearData t (a (ell t))-M.linearData t (b (ell t))) :=
    (map_sub (scaleEquiv d (-M.h) ht.1) _ _).symm
  rw [he,mul_assoc]
  exact (M.unscale_estimate ht.1 ((h.iff_data ht.1).mpr (ha.sub hb))).trans
    (mul_le_mul_of_nonneg_left (h.forward ht.1 ht.2 (ha.sub hb)) (by positivity))

lemma ell_mem (ht : t ∈ Icc (0:ℝ) B) : ell t ∈ Icc 0 (ell B) :=
  ⟨ell_nonneg ht.1,Real.log_le_log (T_pos ht.1) (add_le_add le_rfl ht.2)⟩

end Model
end FLRW
