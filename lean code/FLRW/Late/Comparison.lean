import FLRW.Late.Integral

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

def laterCost (M : Model d) (U : LowConstants) (D C K : ℝ) :=
  (2*M.pfCost U+M.lateCost U D C*(1/(M.lateRate U/2)))*M.transferCost U^2*K

def laterError (M : Model d) (U : LowConstants) (D C : ℝ) :=
  M.lateCost U D C * M.transferCost U

def laterTail (M : Model d) (s η δ A : ℝ) (j : ℕ) :=
  M.bandTail s (3*η) δ j*(1+bandEnd A j)^2

lemma laterCost_pos (M : Model d) (U : LowConstants) (hd : 0 < D) (hc : 0 < C)
    (hk : SquareDecay (M.lateRate U) K) : 0 < M.laterCost U D C K := by
  have := M.lateCost_pos U hd hc
  have := M.pfCost_pos U
  have := M.lateRate_pos U
  have := M.transferCost_pos U
  have := hk.pos
  unfold laterCost
  positivity

lemma laterError_pos (M : Model d) (U : LowConstants) (hd : 0 < D) (hc : 0 < C) :
    0 < M.laterError U D C := mul_pos (M.lateCost_pos U hd hc) (M.transferCost_pos U)

lemma laterTail_nn (M : Model d) (s η : ℝ) (hd : 0 ≤ δ) (A : ℝ) (j : ℕ) :
    0 ≤ M.laterTail s η δ A j := mul_nonneg (M.bandTail_nn _ _ hd _) (sq_nonneg _)

lemma LowBounds.vector_bound (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (hk : SquareDecay (M.lateRate U) K) (hj : 1 ≤ j)
    (hy : y ∈ Icc (M.transition j) (bandEnd A j))
    (hX : ∀ t ∈ Icc (M.transition j) (bandEnd A j), ‖M.compensated P a j W t‖ ≤ X) :
    ‖M.compensated P a j W y-M.compensated P a j W (M.transition j)‖ ≤
      M.laterCost U D C K*δ^M.k*X+M.laterError U D C*M.laterTail s η δ A j := by
  have ht := hy.1.trans hy.2
  have h0 := M.transition_nn j
  have h1 := h.endpoint hk hy.1 (hX _ hy)
  have h2 := h.endpoint hk le_rfl (hX (M.transition j) (left_mem_Icc.mpr ht))
  rw [norm_sub_rev] at h2
  have h3 := h.integral he hc hk hj hy hX
  have h4 := mul_le_mul_of_nonneg_left (show y-M.transition j ≤ 1+bandEnd A j by linarith [hy.2])
    (mul_nonneg (mul_nonneg (M.laterError_pos U he.cost hc.pos).le
      (M.bandTail_nn s (3*η) h.nonneg j)) (show 0 ≤ 1+bandEnd A j by linarith))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (M.lateModified P a j W y) _).trans
    ((add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _
      (M.lateModified P a j W (M.transition j)) _).trans (add_le_add h3 h2))).trans ?_)
  unfold laterCost laterError laterTail at *
  linarith only [h4]

end FLRW.Model

namespace FLRW.Late
variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {x y z c e : ℝ}

lemma vector_absorb (h : ContinuousOn f (Icc x z)) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (he : 0 ≤ e) (hv : ∀ D, (∀ t ∈ Icc x z, ‖f t‖ ≤ D) →
      ∀ t ∈ Icc x z, ‖f t-f x‖ ≤ c*D+e) (hy : y ∈ Icc x z) :
    ‖f y‖ ≤ 2*‖f x‖+2*e ∧ ‖f y-f x‖ ≤ 2*c*‖f x‖+2*e := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨y,hy⟩ h.norm
  have hD : ∀ t ∈ Icc x z, ‖f t‖ ≤ ‖f u‖ := fun _ ht => hm ht
  have hv' := hv _ hD
  have hu' : ‖f u‖ ≤ 2*‖f x‖+2*e := by
    linarith [norm_le_norm_sub_add (f u) (f x),hv' u hu,
      mul_le_mul_of_nonneg_right hc' (norm_nonneg (f u))]
  exact ⟨(hD _ hy).trans hu',by
    linarith [hv' _ hy,mul_le_mul_of_nonneg_left hu' hc,mul_le_mul_of_nonneg_right hc' he]⟩

end FLRW.Late
