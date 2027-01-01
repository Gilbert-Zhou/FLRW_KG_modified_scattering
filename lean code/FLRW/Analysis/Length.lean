import FLRW.Analysis.Product

/-! Length of a finite tuple of L² vector fields and the exact norm identity. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ}

theorem gradLength_sq (U : Fin d → CField d) (x : Space d) :
    ‖gradLength U x‖^2 = ∑ i, ‖U i x‖^2 := by
  rw [Real.norm_eq_abs,sq_abs,gradLength,Real.sq_sqrt (by positivity)]

theorem gradLength_mem (U : Fin d → CField d) : MemLp (gradLength U) 2 volume := by
  have hi : Integrable (fun x => ∑ i, ‖U i x‖^2) :=
    integrable_finsetSum _ fun i _ => lp_sq_integrable (U i)
  have hm : AEStronglyMeasurable (gradLength U) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp_rw [gradLength_sq]
  exact hi

def lengthField (U : Fin d → CField d) : RField d := (gradLength_mem U).toLp _

theorem lengthField_ae (U : Fin d → CField d) :
    (lengthField U : Space d → ℝ) =ᵐ[volume] gradLength U :=
  (gradLength_mem U).coeFn_toLp

theorem gradNorm_sq (U : Fin d → CField d) :
    gradNorm U ^ 2 = ∑ i, ‖U i‖^2 := Real.sq_sqrt (by positivity)

theorem gradNorm_component (U : Fin d → CField d) (i : Fin d) : ‖U i‖ ≤ gradNorm U := by
  apply le_of_sq_le_sq _ (show 0 ≤ gradNorm U from sqrt_nonneg _)
  rw [gradNorm_sq]
  exact Finset.single_le_sum (f := fun j => ‖U j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem lengthField_norm (U : Fin d → CField d) : ‖lengthField U‖ = gradNorm U := by
  have he : (fun x => ‖lengthField U x‖^2) =ᵐ[volume] fun x => ∑ i, ‖U i x‖^2 := by
    filter_upwards [lengthField_ae U] with x hx
    rw [hx,gradLength_sq]
  apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ gradNorm U from sqrt_nonneg _)).mp
  rw [lp_two_sq,integral_congr_ae he,
    integral_finsetSum _ (fun i _ => lp_sq_integrable (U i)),gradNorm_sq]
  simp_rw [← lp_two_sq]

theorem lengthField_mul {W : CField d} {G A : Fin d → CField d}
    (h : ∀ i, ∀ᵐ x ∂volume, A i x = (‖W x‖:ℂ) * G i x) :
    ∀ᵐ x ∂volume, lengthField A x = ‖W x‖ * gradLength G x := by
  filter_upwards [lengthField_ae A,ae_all_iff.mpr h] with x hx hh
  rw [hx,gradLength,gradLength]
  simp only [hh,norm_mul,Complex.norm_real,norm_norm,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

end FLRW
