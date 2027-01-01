import FLRW.Analysis.DifferenceCriterion

/-! The modulus as a complex L² function. No division on the zero set. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {u : CField d} {w : Space d → ℂ}

theorem modulus_mem (u : CField d) :
    MemLp (fun x => (‖u x‖:ℂ)) 2 volume := by
  refine (Lp.memLp u).of_le
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u).norm) ?_
  filter_upwards with x
  simp

def modulus (u : CField d) : CField d := (modulus_mem u).toLp _

theorem modulus_ae (u : CField d) :
    (modulus u : Space d → ℂ) =ᵐ[volume] fun x => (‖u x‖:ℂ) :=
  (modulus_mem u).coeFn_toLp

theorem Rep.modulus_rep (hw : Rep u w) :
    Rep (modulus u) (fun x => (‖w x‖:ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp hw.1.norm,?_⟩
  filter_upwards [hw.2,modulus_ae u] with x hx hx'
  rw [hx,hx']

theorem dq_modulus (u : CField d) (i : Fin d) (h : ℝ) :
    ‖dq i h (modulus u)‖ ≤ ‖dq i h u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [dq_rep i h (modulus_ae u).symm,dq_ae i h u] with x hx hy
  rw [hx,hy,norm_smul,norm_smul,← Complex.ofReal_sub,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (norm_nonneg _)

theorem InH.modulus_H1 (hu : InH 1 0 u) : InH 1 0 (modulus u) := by
  apply inH_of_dq
  exact fun i => ⟨‖gradient hu i‖,.of_forall fun h =>
    (dq_modulus _ _ _).trans ((gradient_spec hu).dq_norm i h)⟩

theorem InH.modulus_deriv (hu : InH 1 0 u) (i : Fin d) :
    ‖gradient hu.modulus_H1 i‖ ≤ ‖gradient hu i‖ :=
  le_of_tendsto ((gradient_spec hu.modulus_H1).dq_tendsto i).norm
    (.of_forall fun h => (dq_modulus _ _ _).trans ((gradient_spec hu).dq_norm i h))

end FLRW
