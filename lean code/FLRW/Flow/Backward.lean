import FLRW.Flow.GrowthComparison
import FLRW.Flow.Bounded

/-! Conditional uniqueness at finite energy. A choice of decay rate for the
constructed trajectories is used only later, when applying this theorem. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace FLRW.Model
variable {d : ℕ} {γ L C : ℝ} {u v : Path d} {a b : Amplitude d}
  {M : Model d} {W : CField d}

theorem BackwardClass.slope_bound (hu : M.BackwardClass γ L W u a)
    (hv : M.BackwardClass γ L W v b) (hp : M.p = M.pc) (hC : M.LipConstant C) (hL : 0 ≤ L)
    {y : ℝ} (hy : 0 ≤ y) :
    ‖M.slope (M.actualForce u) y - M.slope (M.actualForce v) y‖ ≤
      C * L ^ M.k * ‖a y - b y‖ := by
  have hU := hu.2.2.1 _ (time_nonneg hy)
  have hV := hv.2.2.1 _ (time_nonneg hy)
  have hF := (Lp.coeFn_sub (M.actualForce u y) (M.actualForce v y)).trans
    ((hu.equation.2.1 y hy).sub (hv.equation.2.1 y hy))
  have hG := M.source_linearAt (time_nonneg hy) (M.actualForce u y - M.actualForce v y)
  rw [M.source_sub] at hG
  rw [slope,slope,M.critical_rate hp,← smul_sub,logForce,logForce]
  exact hC _ (time_nonneg hy) _ hL _ _ _ _ _ _ (hu.2.1 y hy) (hv.2.1 y hy)
    hU.1 hU.2 hV.1 hV.2 hF hG

theorem BackwardClass.agree (hu : M.BackwardClass γ L W u a)
    (hv : M.BackwardClass γ L W v b) (hp : M.p = M.pc) (hC : M.LipConstant C)
    (hL : 0 ≤ L) (hlt : C * L ^ M.k < γ) :
    EqOn a b forwardTime ∧ EqOn u v forwardTime := by
  obtain ⟨hca,_,hda⟩ := hu.equation
  obtain ⟨hcb,_,hdb⟩ := hv.equation
  obtain ⟨A,_,hA⟩ := hu.2.2.2
  obtain ⟨B,_,hB⟩ := hv.2.2.2
  have herr : ∀ᶠ y in atTop, ‖a y - b y‖ ≤ (A+B) * exp (-γ*y) := by
    filter_upwards [hA,hB] with y hx hy
    rw [add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub (a y) (M.R y W) (b y)).trans ?_
    rw [norm_sub_rev (M.R y W)]
    exact add_le_add hx hy
  have he := exponential_uniqueness (a := fun y => a y - b y)
    (g := fun y => M.slope (M.actualForce u) y - M.slope (M.actualForce v) y)
    (hca.sub hcb) (fun y hy => (hda y hy).sub (hdb y hy))
    (fun _ hy => hu.slope_bound hv hp hC hL hy.le) hlt herr
  have hab : EqOn a b forwardTime := fun _ hy => sub_eq_zero.mp (he _ hy)
  exact ⟨hab,hu.2.1.unique_path hv.2.1 hab⟩

theorem backwardUnique (M : Model d) (hp : M.p = M.pc) : M.BackwardUnique :=
  ⟨M.lipFactor,M.lipFactor_pos,M.lipConstant,
    fun _ _ hL hgap _ _ _ _ _ hu hv => hu.agree hv hp M.lipConstant hL hgap⟩

end FLRW.Model
