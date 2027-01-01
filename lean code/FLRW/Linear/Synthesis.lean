import FLRW.Linear.Action

/-! Existence of both real data and amplitudes in the finite-energy range. -/
noncomputable section
open MeasureTheory Set Real
namespace FLRW
variable {d : ℕ}

theorem weight_half_sq (ξ : Space d) : weight (1/2) 0 ξ ^ 2 = bracket ξ := by
  rw [weight_noLog,← Real.rpow_mul_natCast (bracket_pos ξ).le]
  norm_num

theorem measurable_quad {f : Space d → CPlane} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun ξ => quad (f ξ)) volume :=
  (hf.fst.norm.pow 2).add (hf.snd.norm.pow 2)

namespace Model
variable (M : Model d) {t : ℝ}

theorem evolve_L2 (ht : 0 ≤ t) {w : CField d} (hw : InH (1/2) 0 w) :
    PairL2 (applySymbol (M.evolve t) (ampPair w)) := by
  have hm := measurable_applySymbol (M.continuous_evolve ht) (freqPair_meas (unpack w))
  refine pairL2_of_quad hm ?_
  apply (hw.pair_integrable.const_mul ((1 + M.velocityBound) * M.energyBound)).mono'
    (measurable_quad hm)
  filter_upwards with ξ
  rw [Real.norm_eq_abs,abs_of_nonneg (quad_nonneg _)]
  refine (M.quad_cost ht ξ _).trans ?_
  simp only [pairDensity,weight_half_sq,applySymbol]
  calc
    _ ≤ (1 + M.velocityBound) *
        (bracket ξ * (M.energyBound * quad (ampPair w ξ))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (M.cost_evolve ht ξ _) (bracket_pos ξ).le)
              (add_nonneg zero_le_one M.velocityBound_pos.le)
    _ = _ := by unfold ampPair; ring

theorem identify_L2 (ht : 0 ≤ t) {u : Data d} (hu : M.InAction (1/2) 0 t u) :
    PairL2 (applySymbol (M.identify t) (freqPair u)) := by
  have hm := measurable_applySymbol (M.continuous_identify ht) (freqPair_meas u)
  refine pairL2_of_quad hm ?_
  unfold InAction at hu
  apply (hu.const_mul M.energyBound).mono' (measurable_quad hm)
  filter_upwards with ξ
  rw [Real.norm_eq_abs,abs_of_nonneg (quad_nonneg _),M.actionDensity_eq,weight_half_sq]
  exact (M.quad_identify ht ξ _).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (M.cost_nonneg _ _ _)
      (one_le_bracket ξ)) M.energyBound_pos.le)

def propagate (ht : 0 ≤ t) {w : CField d} (hw : InH (1/2) 0 w) : Data d :=
  reconstruct (M.evolve_L2 ht hw)

def extract (ht : 0 ≤ t) {u : Data d} (hu : M.InAction (1/2) 0 t u) : CField d :=
  pack (reconstruct (M.identify_L2 ht hu))

theorem propagate_spec (ht : 0 ≤ t) {w : CField d} (hw : InH (1/2) 0 w) :
    M.Spectral t w (M.propagate ht hw) :=
  reconstruct_spec _ ((freqPair_hermitian (unpack w)).apply (M.evolve_neg ht))

theorem extract_spec (ht : 0 ≤ t) {u : Data d} (hu : M.InAction (1/2) 0 t u) :
    M.Spectral t (M.extract ht hu) u :=
  spectral_of_inverse ht (reconstruct_amplitude _ ((freqPair_hermitian u).apply (M.identify_neg ht)))

theorem extract_propagate (ht : 0 ≤ t) {w : CField d} (hw : InH (1/2) 0 w) :
    M.extract ht ((M.propagate_spec ht hw).inAction ht hw) = w :=
  (M.extract_spec ht _).unique_amp (M.propagate_spec ht hw) ht

theorem propagate_extract (ht : 0 ≤ t) {u : Data d} (hu : M.InAction (1/2) 0 t u) :
    M.propagate ht ((M.extract_spec ht hu).inH ht hu) = u :=
  (M.propagate_spec ht _).unique_data (M.extract_spec ht hu)

def spectralEquiv (ht : 0 ≤ t) :
    {w : CField d // InH (1/2) 0 w} ≃ {u : Data d // M.InAction (1/2) 0 t u} where
  toFun w := ⟨M.propagate ht w.2,(M.propagate_spec ht w.2).inAction ht w.2⟩
  invFun u := ⟨M.extract ht u.2,(M.extract_spec ht u.2).inH ht u.2⟩
  left_inv w := Subtype.ext (M.extract_propagate ht w.2)
  right_inv u := Subtype.ext (M.propagate_extract ht u.2)

end Model
end FLRW
