import FLRW.Fractional.Derivative

/-! Quantitative two-sided equivalence for nonintegral orders and for S=2. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d n : ℕ} {ρ : ℝ} {u : CField d} {V : Fin d → CField d}

def differenceTotal (ρ : ℝ) (u : CField d) (V : Fin d → CField d) :=
  ‖u‖^2 + ∑ i, ∫ z, diffForm ρ i (V i) z

theorem dirEnergy_nonneg (s : ℝ) (i : Fin d) (u : CField d) : 0 ≤ dirEnergy s i u :=
  integral_nonneg (dirDensity_nonneg _ _ _)

theorem shift_nonneg_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    a + c*b ≤ max 1 c * (a+b) := by
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left ha (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)

theorem PureDerivs.upper (h : PureDerivs n u V) (hp : 0 < ρ) (hq : ρ < 1)
    (hu : InH (n+ρ) 0 u) :
    (∀ i, Integrable (diffForm ρ i (V i))) ∧
    differenceTotal ρ u V ≤ max 1 (diffConst ρ) * ((d:ℝ)+1) * hNorm (n+ρ) 0 u ^ 2 := by
  have hi := (h.diff_characterization hp hq).mp hu
  refine ⟨hi,?_⟩
  rw [differenceTotal,h.diff_sum hp hq hi,mul_assoc]
  exact (shift_nonneg_sum (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
    dirEnergy_nonneg _ i _) _).trans
    (mul_le_mul_of_nonneg_left (hu.dirEnergy_sum (by positivity))
      (le_trans zero_le_one (le_max_left _ _)))

theorem PureDerivs.lower (h : PureDerivs n u V) (hp : 0 < ρ) (hq : ρ < 1)
    (hi : ∀ i, Integrable (diffForm ρ i (V i))) :
    InH (n+ρ) 0 u ∧ hNorm (n+ρ) 0 u ^ 2 ≤
      ((d:ℝ)+1)^((n:ℝ)+ρ) * max 1 (diffConst ρ)⁻¹ * differenceTotal ρ u V := by
  obtain ⟨hu,hb⟩ := inH_of_directions (by positivity : 0 < (n:ℝ)+ρ)
    (fun i => (h.diff_iff hp hq i).mp (hi i))
  refine ⟨hu,hb.trans ?_⟩
  rw [mul_assoc,differenceTotal,h.diff_sum hp hq hi]
  have hc := diffConst_pos hp hq
  have he := shift_nonneg_sum (sq_nonneg ‖u‖) (mul_nonneg hc.le (Finset.sum_nonneg
    (s := Finset.univ) (fun i _ => dirEnergy_nonneg (n+ρ) i u))) (diffConst ρ)⁻¹
  rw [inv_mul_cancel_left₀ hc.ne'] at he
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem PureDerivs.integer (h : PureDerivs n u V) (hn : 0 < n) :
    InH n 0 u ∧
    hNorm n 0 u ^ 2 ≤ ((d:ℝ)+1)^(n:ℝ) * (‖u‖^2 + ∑ i, ‖V i‖^2) ∧
    ‖u‖^2 + ∑ i, ‖V i‖^2 ≤ ((d:ℝ)+1) * hNorm n 0 u ^ 2 := by
  obtain ⟨hu,hb⟩ := inH_of_directions (by positivity : (0:ℝ) < n)
    (fun i => (h.energy i).1)
  have he : (∑ i, dirEnergy n i u) = ∑ i, ‖V i‖^2 :=
    Finset.sum_congr rfl fun i _ => (h.energy i).2
  rw [← he]
  exact ⟨hu,hb,hu.dirEnergy_sum (by positivity)⟩

theorem inH_two_iff : InH 2 0 u ↔ ∃ V, PureDerivs 2 u V := by
  constructor
  · exact fun hu => hu.pure (by norm_num)
  rintro ⟨V,h⟩
  simpa using (h.integer (by decide)).1

end FLRW
