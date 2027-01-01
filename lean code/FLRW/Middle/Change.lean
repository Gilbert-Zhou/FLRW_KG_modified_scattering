import FLRW.Middle.Rate

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Sylvester
open Complex (I)
open Middle

lemma LowBounds.middle_change (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D) (ha : 2/M.σ ≤ A)
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 < C) (hj : 1 ≤ j)
    (hx : M.firstTime j ≤ x) (hxy : x ≤ y) (hy : y ≤ M.transition j)
    (hX : ∀ t ∈ Icc x y, ‖zPath P a j t‖ ≤ X)
    (herr : ∀ t ∈ Icc x y, M.middleApprox P s η c C δ a j W t) :
    ‖M.bandEnergy P a j W y-M.bandEnergy P a j W x‖ ≤ M.variationCost U D C *
      (δ^M.k*X^2*M.middleIntegral c+M.bandTail s (3*η) δ j*X*(y-x)) := by
  have hu := mul_nonneg (rpow_nonneg h.nonneg M.k) (sq_nonneg X)
  have hA := (((middleWeight_acc hc hx hy).mul hu).add
    (Accumulation.const x y (M.bandTail s (3*η) δ j*X))).mul
      (M.variationCost_pos U he.cost hC).le
  refine hA.change hxy (fun t ht =>
    (h.energy_deriv P hj (hx.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => h.energy_deriv P hj (hx.trans ht.1.le)) ?_
  intro t ht
  exact h.rate_bound he ha hc1 hC hj ⟨hx.trans ht.1.le,ht.2.le.trans hy⟩
    (hX t (Ioo_subset_Icc_self ht)) (herr t (Ioo_subset_Icc_self ht))

lemma LowBounds.middle_energy (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D) (ha : 2/M.σ ≤ A)
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 < C) (hj : 1 ≤ j)
    (hx : M.firstTime j ≤ x) (hxy : x ≤ y) (hy : y ≤ M.transition j)
    (hX : ∀ t ∈ Icc x y, ‖zPath P a j t‖ ≤ X)
    (herr : ∀ t ∈ Icc x y, M.middleApprox P s η c C δ a j W t) :
    |‖zPath P a j y‖^2 - ‖zPath P a j x‖^2| ≤
      (4*M.corrCost U+M.variationCost U D C*M.middleIntegral c)*(δ^M.k*X^2) +
      M.variationCost U D C*(M.bandTail s (3*η) δ j*X)*(y-x) := by
  have h1 := h.energy_endpoint ⟨hx,hxy.trans hy⟩ (hX x (left_mem_Icc.mpr hxy))
  have h2 := h.energy_endpoint ⟨hx.trans hxy,hy⟩ (hX y (right_mem_Icc.mpr hxy))
  have h3 := h.middle_change he ha hc hc1 hC hj hx hxy hy hX herr
  rw [Real.norm_eq_abs] at h3
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

end FLRW.Model
