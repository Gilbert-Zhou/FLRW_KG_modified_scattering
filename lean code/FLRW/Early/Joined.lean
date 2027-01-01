import FLRW.Compare.Matched
import FLRW.Early.Absorb

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {D x t : ℝ}

def earlierCost (M : Model d) (U : LowConstants) (D C : ℝ) :=
  2*M.gainCost U/M.α + M.secondCost U D C

def earlierError (M : Model d) (U : LowConstants) (D C : ℝ) :=
  2*M.tailCost D + M.secondV U D C

lemma earlierCost_pos (M : Model d) (U : LowConstants) (hd : 0 < D) (hc : 0 < C) :
    0 < M.earlierCost U D C := add_pos
  (div_pos (mul_pos (by norm_num) (M.gainCost_pos U)) M.α_pos) (M.secondCost_pos U hd hc)

lemma earlierError_pos (M : Model d) (U : LowConstants) (hd : 0 < D) (hc : 0 < C) :
    0 < M.earlierError U D C := add_pos
  (mul_pos (by norm_num) (M.tailCost_pos hd)) (M.secondV_pos U hd hc)

def earlierTail (M : Model d) (s η δ A : ℝ) (j : ℕ) :=
  M.bandTail s (3*η) δ j * (1+bandEnd A j)

lemma earlierTail_nn (M : Model d) (s η : ℝ) (hδ : 0 ≤ δ) (ha : 2/M.σ ≤ A) (j : ℕ) :
    0 ≤ M.earlierTail s η δ A j :=
  mul_nonneg (M.bandTail_nn _ _ hδ _) (add_nonneg zero_le_one
    ((M.transition_nn j).trans (end_ge ha j)))

theorem LowBounds.early_energy (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (ha : 2/M.σ ≤ A) (hj : 1 ≤ j)
    (hn : 0 ≤ X) (hX : ∀ t ∈ Icc 0 (M.transition j), ‖zPath P a j t‖ ≤ X)
    (hx : x ∈ Icc 0 (M.transition j)) (hy : y ∈ Icc 0 (M.transition j)) :
    |‖zPath P a j y‖^2 - ‖zPath P a j x‖^2| ≤
      M.earlierCost U D C * δ^M.k * X^2 +
      M.earlierError U D C * M.earlierTail s η δ A j * X := by
  let E := M.bandTail s (3*η) δ j
  let L := 1+bandEnd A j
  have hL : 0 ≤ L := add_nonneg zero_le_one ((M.transition_nn j).trans (end_ge ha j))
  have hE : 0 ≤ E := M.bandTail_nn _ _ h.nonneg _
  have hn' := h.nonneg
  have h1 := M.α_pos
  have h2 := M.gainCost_pos U
  have h3 := M.tailCost_pos he.cost
  have h4 := M.secondV_pos U he.cost hc.pos
  have h5 := M.secondCost_pos U he.cost hc.pos
  have ht := (M.transition_nn j).trans (end_ge ha j)
  have hsub (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ M.transition j) : y-x ≤ L := by
    unfold L
    linarith [end_ge ha j]
  let P₁ := (2*M.gainCost U/M.α)*(δ^M.k*X^2)+(2*M.tailCost D)*(E*X)*L
  let P₂ := M.secondCost U D C*(δ^M.k*X^2)+M.secondV U D C*(E*X)*L
  have hP : P₁+P₂ = M.earlierCost U D C*δ^M.k*X^2+
      M.earlierError U D C*M.earlierTail s η δ A j*X := by
    unfold P₁ P₂ earlierCost earlierError earlierTail L E
    ring
  rw [← hP]
  refine Early.patch (f:=fun t => ‖zPath P a j t‖^2)
    (by unfold P₁; positivity) (by unfold P₂; positivity) (T:=M.firstTime j) ?_ ?_ hx hy
  · intro l r hl hlr hr
    have hr' := hr.trans (M.firstTime_le j)
    refine (h.first_energy he ha hj hl hlr hr (fun t ht =>
      hX t ⟨hl.trans ht.1,ht.2.trans hr'⟩)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsub l r hl hr')
      (by change 0 ≤ 2*M.tailCost D*(E*X); positivity))
  intro l r hl hlr hr
  have hl' := (M.firstTime_nn j).trans hl
  refine (h.second_energy he hc ha hj hl hlr hr (fun t ht =>
    hX t ⟨hl'.trans ht.1,ht.2.trans hr⟩)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsub l r hl' hr)
    (by change 0 ≤ M.secondV U D C*(E*X); positivity))

end FLRW.Model
