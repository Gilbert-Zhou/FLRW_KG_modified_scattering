import FLRW.Flow.ZeroSolution
import FLRW.TerminalDefinitions
import FLRW.Energy
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Semantic witnesses for the nonzero branches, and the zero comparison
trajectory in both parts of Theorem 1.5. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

#check MeasureTheory.norm_indicatorConstLp
#check Metric.measure_ball_pos
#print axioms MeasureTheory.norm_indicatorConstLp
#print axioms Metric.measure_ball_pos

namespace FLRW.Semantics
variable {d : ℕ} {s r ε : ℝ}

theorem small_nonzero (d : ℕ) (hs : 0 < s) (r : ℝ) (hε : 0 < ε) :
    ∃ u : CField d, u ≠ 0 ∧ u ∈ (H d s r).BallAt 0 ε := by
  have hp := Metric.measure_ball_pos volume (0 : Space d) zero_lt_one
  have hf : volume (Metric.ball (0 : Space d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  let F : CField d := indicatorConstLp 2 measurableSet_ball hf (1:ℂ)
  have hF : 0 < ‖F‖ := by
    unfold F
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' hf) _
  let v := (ε/(2*‖F‖)) • F
  have hv : ‖v‖ = ε/2 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
  let h := coerciveWeight_of_pos (d:=d) hs r
  have hu := synthesise_mem h v
  have he : hNorm s r (synthesise h v) = ε/2 := by
    rw [← norm_coord hu,coord_synthesise,hv]
  refine ⟨synthesise h v,fun hz => ?_,hu,?_⟩
  · rw [hz,hNorm_zero] at he
    linarith
  · change hNorm s r (synthesise h v - 0) < ε
    rw [sub_zero,he]
    linarith

theorem physical_ball (M : Model d) (hs : 1/2 ≤ s) (hε : 0 < ε) :
    ∃ D : Data d, D ≠ 0 ∧ D ∈ (DataSpace d s).BallAt 0 ε := by
  have hA : M.initialAmp 0 = 0 := M.amplitudeOf_zero.trace.1.symm
  have hD : M.initialData 0 = 0 := M.amplitudeOf_zero.trace.2.symm
  obtain ⟨δ,hδ,h⟩ := (M.initialHomeo hs).2.1.2.2 0 (inH_zero _ _) ε hε
  obtain ⟨X,hX,h₁,h₂⟩ := small_nonzero d (show 0 < s by linarith) 0 hδ
  refine ⟨M.initialData X,fun hz => ?_,M.initialData_mem hs h₁,?_⟩
  · have he := M.initialAmp_data hs (show InH s 0 X from h₁)
    rw [hz,hA] at he
    exact hX he.symm
  · have hd := h X h₁ h₂
    rw [hD] at hd
    exact hd

theorem terminal_ball (M : Model d) {P : SquarePartition d} {b : ℝ}
    (hs : 0 < s) (hT : M.TerminalGeometry s r b P) (hε : 0 < ε) :
    ∃ W : CField d, W ≠ 0 ∧ W ∈ (M.Terminal P s r b).BallAt 0 ε := by
  have hi : (H d s (r+1)).Embeds (M.Terminal P s r b) := hT.2.2.2.1
  obtain ⟨δ,hδ,h⟩ := hi.2.2 0 (inH_zero _ _) ε hε
  obtain ⟨W,hW,h₁,h₂⟩ := small_nonzero d hs (r+1) hδ
  exact ⟨W,hW,hi.2.1 h₁,h W h₁ h₂⟩

theorem zero_comparison (M : Model d) :
    M.EnergySolution 0 ∧ M.EnergyIdentity 0 ∧ M.Linear (1/2) 0 ∧
      Model.StrongCompares (0 : Path d) 0 ∧ Model.Compares (0 : Path d) 0 := by
  have hs : M.EnergySolution 0 := ⟨data_onPath_zero _,
    weakSystem_zero _ _ _ _ (fun _ => by simp [Model.N])⟩
  refine ⟨hs,?_,M.linear_zero _,?_,?_⟩
  · have hr : (fun x => |(0 : RField d) x| ^ (M.p+1)) =ᵐ[volume] fun _ => (0:ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Space d))] with x hx
      rw [hx,Pi.zero_apply,abs_zero,Real.zero_rpow (by linarith [M.power])]
    have hp : M.potentialIntegral (0 : RField d) = 0 := by
      rw [Model.potentialIntegral,integral_congr_ae hr,integral_zero]
    have hg : WeakGradient (0 : CField d) 0 := by
      intro i ψ _ _
      have he : (fun x => partialR i ψ x • (0 : CField d) x + ψ x • (0 : CField d) x)
          =ᵐ[volume] fun _ => (0 : ℂ) := by
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with x hx
        simp only [hx,Pi.zero_apply,smul_zero,add_zero]
      exact ⟨(integrable_zero _ _ _).congr he.symm,(integral_congr_ae he).trans (integral_zero _ _)⟩
    refine ⟨0,?_,?_⟩
    · intro t _
      simp only [Pi.zero_apply,Prod.fst_zero,map_zero]
      exact ⟨hg,(integrable_zero _ _ _).congr hr.symm⟩
    · have h₀ : gradNorm (0 : Fin d → CField d) = 0 := by simp [gradNorm]
      simp only [Pi.zero_apply,Model.energy,Model.E₀,Model.energyRate,h₀,Prod.fst_zero,
        Prod.snd_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        mul_zero,zero_add,add_zero,zero_div,hp,sub_zero]
      exact ⟨fun R _ => ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const,
        .of_forall fun t => hasDerivAt_const t 0⟩
  · simp [Model.StrongCompares,dataNorm,tendsto_const_nhds]
  · simp [Model.Compares,tendsto_const_nhds]

end FLRW.Semantics

#print axioms FLRW.Semantics.small_nonzero
#print axioms FLRW.Semantics.physical_ball
#print axioms FLRW.Semantics.terminal_ball
#print axioms FLRW.Semantics.zero_comparison
