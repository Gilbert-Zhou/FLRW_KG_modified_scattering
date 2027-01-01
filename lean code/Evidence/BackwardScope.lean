import FLRW.Main

/-! Extract exactly the conditional assertion for the conjugated equation.
This checks the public statement, without assuming a permitted construction
order, a smallness bound, an energy identity, or a fixed initial condition. -/
noncomputable section
open Filter Topology Set
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {V : Path d} {a : Amplitude d}
  {γ L : ℝ} {W : CField d}

theorem finiteEnergy_unscale (h : M.EnergySolution V) :
    M.Solves (1/2) (M.unscale V) :=
  ⟨(M.v_onPath_iff _ _).mp (h.1.congr (M.v_unscale V)),
   M.physical_of_reduced h.2⟩

/-- The exact linear inverse exists automatically for every energy solution. -/
theorem energy_has_amplitude (h : M.EnergySolution V) :
    ∃ a : Amplitude d, ∀ y ≥ (0:ℝ), M.LinearAt (time y) (a y) (V (time y)) := by
  obtain ⟨a,_,ha⟩ := M.amplitudeOf_exists le_rfl (finiteEnergy_unscale h).1
  refine ⟨a,fun y hy => ?_⟩
  rw [← M.v_unscale V (time_nonneg hy)]
  exact ha y hy

/-- Equation (3.6), with a separate eventual constant for each competitor. -/
def FiniteEnergyTail (M : Model d) (γ L : ℝ) (W : CField d)
    (V : Path d) (a : Amplitude d) : Prop :=
  M.EnergySolution V ∧
  (∀ y ≥ (0:ℝ), M.LinearAt (time y) (a y) (V (time y))) ∧
  (∀ t ≥ (0:ℝ), Bounded (V t).1 ∧ supNorm (V t).1 ≤ L) ∧
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in atTop, ‖a y - M.R y W‖ ≤ K * Real.exp (-γ*y)

theorem FiniteEnergyTail.toPhysical (h : M.FiniteEnergyTail γ L W V a) :
    M.BackwardClass γ L W (M.unscale V) a := by
  refine ⟨finiteEnergy_unscale h.1,?_,?_,h.2.2.2⟩
  · intro y hy
    rw [M.v_unscale V (time_nonneg hy)]
    exact h.2.1 y hy
  · intro t ht
    rw [M.v_unscale V ht]
    exact h.2.2.1 t ht

theorem energy_backward_scope (M : Model d) (hp : M.p = M.pc) :
    ∃ C : ℝ, 0 < C ∧ M.LipConstant C ∧
    ∀ γ L : ℝ, 0 ≤ L → C * L ^ M.k < γ →
    ∀ W : CField d, ∀ U V : Path d, ∀ a b : Amplitude d,
    M.FiniteEnergyTail γ L W U a → M.FiniteEnergyTail γ L W V b →
      EqOn a b forwardTime ∧ EqOn U V forwardTime := by
  obtain ⟨C,hC,hLip,uniq⟩ := (FLRW.scattering d M).1 hp
  refine ⟨C,hC,hLip,?_⟩
  intro γ L hL hgap W U V a b hU hV
  obtain ⟨ha,hu⟩ := uniq γ L hL hgap W _ _ a b hU.toPhysical hV.toPhysical
  refine ⟨ha,fun t ht => ?_⟩
  rw [← M.v_unscale U ht, ← M.v_unscale V ht]
  exact congrArg (M.rescale t) (hu ht)

end FLRW.Model

example : FLRW.EdSStatement := FLRW.edsScattering
example : FLRW.ScatteringStatement := FLRW.scattering
example : FLRW.TerminalStatement := FLRW.terminalHomeomorph
example : FLRW.GrowthStatement := FLRW.growthLimits
example : FLRW.MainStatement := FLRW.main

#print FLRW.ScatteringStatement
#print FLRW.Model.BackwardUnique
#print FLRW.Model.BackwardClass
#print FLRW.Model.EnergySolution
#print FLRW.Model.FiniteEnergyTail
#print FLRW.Model.PairedDirections
#print FLRW.Model.WaveMaps
#print axioms FLRW.Model.energy_has_amplitude
#print axioms FLRW.Model.energy_backward_scope
#print axioms FLRW.Model.BackwardClass.agree
#print axioms FLRW.edsScattering
#print axioms FLRW.scattering
#print axioms FLRW.terminalHomeomorph
#print axioms FLRW.growthLimits
#print axioms FLRW.main
