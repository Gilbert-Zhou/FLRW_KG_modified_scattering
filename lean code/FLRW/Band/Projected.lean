import FLRW.Band.Commute

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {M : Model d} {s b r t y : ℝ} {u : CField d}

theorem project_hBound (j : ℕ) (h : InH s r u) :
    HBound s r (P.project j u) (hNorm s r u) := by
  have hh : HBound s r (P.project j u) (1*hNorm s r u) := by
    refine hBound_of_fourier h zero_le_one ?_
    filter_upwards [P.project_ae j u] with ξ hx
    rw [hx,one_mul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (P.abs_symbol_le j ξ))
      (weight_pos _ _ _).le
  rwa [one_mul] at hh

lemma project_source (j : ℕ) (ht : 0 ≤ t) (F : RField d) :
    P.project j (M.source t F) = M.source t (P.realProj j F) := by
  have h := P.spectral j (M.source_spec ht F)
  simp only [dataProj,P.realProj_zero] at h
  exact h.unique_amp (M.source_spec ht _) ht

lemma project_disp (j : ℕ) (hy : 0 ≤ y) (hu : InH (1/2) 0 u) :
    P.realProj j (M.disp y u) = M.disp y (P.project j u) := by
  have ht := time_nonneg hy
  exact congrArg Prod.fst ((P.spectral j (M.linearData_spec ht hu)).unique_data
    (M.linearData_spec ht (P.project_hBound j hu).1))

lemma project_real_smul (j : ℕ) (a : ℝ) (u : CField d) :
    P.project j (a • u) = a • P.project j u :=
  ((P.op j).restrictScalars ℝ).map_smul a u

lemma project_rhs (j : ℕ) (hy : 0 ≤ y) :
    P.project j (M.rhs y u) =
      M.logRate y • M.source (time y) (P.realProj j (M.forcing y u)) := by
  rw [Model.rhs,P.project_real_smul,P.project_source j (time_nonneg hy)]

end FLRW.SquarePartition
