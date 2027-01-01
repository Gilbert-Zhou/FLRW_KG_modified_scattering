import FLRW.Band.Time

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}


structure BandLinearization (M : Model d) (P : SquarePartition d) (s b η A C D : ℝ) : Prop where
  cost : 0 < D
  power : ∀ {j : ℕ}, 1 ≤ j → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ {v : RField d},
    HBound b 0 (complexify v) (C*δ*(1+bandEnd A j)^3) →
      ‖P.project j (complexify (M.powerField v)) -
        df M.powerD (complexify v) (P.project j (complexify v))‖ ≤ D * M.bandTail s (3*η) δ j
  rot : ∀ {j : ℕ}, 1 ≤ j → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ {u : CField d},
    HBound b 0 u (C*δ*(1+bandEnd A j)^3) → ∀ {t : ℝ}, |t| ≤ bandEnd A j →
      ‖P.project j (M.R t u) - df (M.phaseD t) u (P.project j u)‖ ≤ D * M.bandTail s (3*η) δ j

theorem BandParameters.lin (h : M.BandParameters s b₁ b S γ ζ η)
    (P : SquarePartition d) (ha : 0 ≤ A) (hc : 0 < C) :
    ∃ D, M.BandLinearization P s b η A C D := by
  obtain ⟨K,hK⟩ := h.paralinear P hc zero_le_one
  obtain ⟨D,hd,hD⟩ := M.bandError_end s hK.pos ha h.eta
  refine ⟨D,hd,?_,?_⟩
  · intro j hj δ hδ h1 u hu
    exact (hK.power hj hδ h1 (le_add_of_nonneg_right (bandEnd_nn ha j)) hu).trans (hD j δ hδ)
  intro j hj δ hδ h1 u hu t ht
  exact (hK.rot hj hδ h1 (le_add_of_nonneg_right (bandEnd_nn ha j)) hu
    (ht.trans (le_add_of_nonneg_left zero_le_one))).trans (hD j δ hδ)

variable {D : ℝ}

theorem LowBounds.power (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j)) :
    ‖P.project j (complexify (M.forcing y (a y))) -
      df M.powerD (complexify (M.disp y (a y))) (P.project j (complexify (M.disp y (a y))))‖ ≤
        D * M.bandTail s (3*η) δ j := by
  have hδ := h.nonneg
  have hp := U.poly_pos
  have h0 := hy.1
  apply he.power hj hδ h.unit
  apply (h.poly.displacement y hy.1).mono
  gcongr
  exact hy.2

theorem LowBounds.rot (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j)) {t : ℝ} (ht : |t| ≤ bandEnd A j) :
    ‖P.project j (M.R t (a y)) - df (M.phaseD t) (a y) (P.project j (a y))‖ ≤
      D * M.bandTail s (3*η) δ j := by
  have hδ := h.nonneg
  have hp := U.poly_pos
  have h0 := hy.1
  refine he.rot hj hδ h.unit ((h.poly.amplitude y hy.1).mono ?_) ht
  gcongr
  exact hy.2

end FLRW.Model
