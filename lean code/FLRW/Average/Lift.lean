import FLRW.Flow.CenteredSize
import FLRW.Composition.Transfer
import FLRW.Analysis.LpDerivative

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {f : Space d → ℂ} {u : CField d} {L C : ℝ}

open Classical in
def fieldOf (f : Space d → ℂ) : CField d :=
  if h : MemLp f 2 volume then h.toLp _ else 0

lemma fieldOf_ae (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * ‖u x‖) :
    (fieldOf f : Space d → ℂ) =ᵐ[volume] f := by
  have h : MemLp f 2 volume := by
    refine ((Lp.memLp u).const_smul C).of_le hf ?_
    filter_upwards [hb] with x hx
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  rw [fieldOf,dite_eq_left h]
  exact h.coeFn_toLp

namespace Model
variable (M : Model d) {z w : ℂ} {v : CField d}

lemma p_power_bound (hz : ‖z‖ ≤ L) : ‖z‖ ^ M.p ≤ L^M.k * ‖z‖ := by
  rw [show M.p = M.k+1 by unfold k; ring,
    Real.rpow_add_of_nonneg (norm_nonneg _) M.k_pos.le zero_le_one,Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hz M.k_pos.le)
    (norm_nonneg _)

def meanField (u : CField d) := fieldOf (fun x => M.resonantField (u x))
def primitiveField (t : ℝ) (u : CField d) := fieldOf (fun x => M.K (u x) t)
def derivativeField (t : ℝ) (u v : CField d) := fieldOf (fun x => M.KD (u x) t (v x))

lemma scaled_p (hz : ‖z‖ ≤ L) (hc : 0 ≤ C) :
    C * ‖z‖ ^ M.p ≤ C * L ^ M.k * ‖z‖ :=
  (mul_le_mul_of_nonneg_left (M.p_power_bound hz) hc).trans_eq (mul_assoc _ _ _).symm

lemma meanField_ae (hu : Bounded u) : Acts M.resonantField u (M.meanField u) := by
  have hc : Continuous M.resonantField := continuous_const.mul M.polarPower_cont
  apply fieldOf_ae (u := u) (C := |M.κ| * supNorm u ^ M.k)
    (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  filter_upwards [hu.ae_le] with x hx
  rw [M.resonant_norm]
  exact M.scaled_p hx (abs_nonneg _)

lemma primitiveField_ae (t : ℝ) (hu : Bounded u) :
    Acts (fun z => M.K z t) u (M.primitiveField t u) := by
  have hc : Continuous (fun z => M.K z t) := by
    have h := M.K_cont.comp ((continuous_id (X := ℂ)).prodMk (continuous_const (y := t)))
    exact h
  apply fieldOf_ae (u := u) (C := M.primitiveConst * supNorm u ^ M.k)
    (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  filter_upwards [hu.ae_le] with x hx
  exact (M.K_norm _ _).trans (M.scaled_p hx M.primitiveConst_pos.le)

lemma KD_apply_bound (t : ℝ) (hz : ‖z‖ ≤ L) (w : ℂ) :
    ‖M.KD z t w‖ ≤ M.primitiveConst * M.p * L^M.k * ‖w‖ :=
  ((M.KD z t).le_opNorm w).trans (mul_le_mul_of_nonneg_right ((M.KD_norm z t).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz M.k_pos.le)
      (mul_pos M.primitiveConst_pos M.p_pos).le)) (norm_nonneg _))

lemma derivativeField_ae (t : ℝ) (hu : Bounded u) (v : CField d) :
    (M.derivativeField t u v : Space d → ℂ) =ᵐ[volume] fun x => M.KD (u x) t (v x) := by
  have hc : Continuous (fun p : ℂ × ℂ => M.KD p.1 t p.2) :=
    by
      have h := M.KD_cont.comp ((continuous_fst (X := ℂ) (Y := ℂ)).prodMk (continuous_const (y := t)))
      exact h.clm_apply continuous_snd
  apply fieldOf_ae (u := v) (C := M.primitiveConst * M.p * supNorm u ^ M.k)
    (hc.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable u).prodMk (Lp.aestronglyMeasurable v)))
  filter_upwards [hu.ae_le] with x hx
  exact M.KD_apply_bound t hx _

end Model
end FLRW
