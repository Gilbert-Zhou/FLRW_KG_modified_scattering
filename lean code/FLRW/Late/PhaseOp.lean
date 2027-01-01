import FLRW.Late.Variation

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open FLRW.Taylor FLRW.Periodic
open Complex (I)
variable {z : ℂ} {v : CField d}

lemma phaseD_time (M : Model d) (y : ℝ) (z : ℂ) :
    HasDerivAt (fun t => M.phaseD t z)
      ((M.movingMean y z).comp (M.phaseD y z)) y := by
  have h := M.phaseD_initial (phase M.κ M.k y z)
  have h0 := (hasDerivAt_id' y).sub_const y
  have ht : HasDerivAt (fun t => M.phaseD (t-y) (phase M.κ M.k y z))
      (M.movingMean y z) y := by
    have h2 := h.scomp_of_eq y h0 (sub_self y).symm
    rw [one_smul] at h2
    exact h2
  have hs := ht.clm_comp (hasDerivAt_const y (M.phaseD y z))
  simp only [M.phaseD_add,sub_add_cancel,ContinuousLinearMap.comp_zero,add_zero] at hs
  exact hs

def phaseOp (M : Model d) (t : ℝ) (W : CField d) := df (M.phaseD t) W

lemma phaseOp_ae (M : Model d) (t : ℝ) (hW : Bounded W) (v : CField d) :
    (M.phaseOp t W v : Space d → ℂ) =ᵐ[volume] fun x => M.phaseD t (W x) (v x) :=
  df_ae (M.phaseD_cont t) hW v

lemma phaseOp_comp (M : Model d) (hW : Bounded W) (t y : ℝ) :
    M.phaseOp t (M.R y W) * M.phaseOp y W = M.phaseOp (t+y) W := by
  apply ContinuousLinearMap.ext
  intro v
  change M.phaseOp _ _ (M.phaseOp _ _ _) = _
  apply Lp.ext
  filter_upwards [M.phaseOp_ae t ((M.R_bounded y _).mpr hW) (M.phaseOp y W v),
    M.phaseOp_ae y hW v,M.phaseOp_ae (t+y) hW v,M.R_ae y W] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4,← ContinuousLinearMap.comp_apply,M.phaseD_add]

lemma phaseOp_zero (M : Model d) (hW : Bounded W) : M.phaseOp 0 W = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [M.phaseOp_ae 0 hW v] with x h1
  rw [h1,M.phaseD_zero]
  rfl

theorem phaseOp_deriv (M : Model d) (hW : Bounded W) (y : ℝ) :
    HasDerivAt (fun t => M.phaseOp t W) (M.meanOp W y * M.phaseOp y W) y := by
  let G := fun t z => (M.movingMean t z).comp (M.phaseD t z)
  have hg : Continuous (Function.uncurry G) := M.movingMean_cont.clm_comp M.phaseD_joint
  have ht := df_deriv (F:=M.phaseD) (G:=G) hW M.phaseD_cont hg M.phaseD_time y
  have he : df (G y) W = M.meanOp W y * M.phaseOp y W :=
    df_comp hW (F:=M.movingMean y) (slice_cont M.movingMean_cont y) (M.phaseD_cont y)
  rw [he] at ht
  exact ht

end FLRW.Model
