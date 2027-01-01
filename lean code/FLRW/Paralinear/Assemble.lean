import FLRW.Paralinear.Power

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace Model
variable {M : Model d} {P : SquarePartition d} {F : ℂ → ℂ} {D : ℂ → Der}
  {s e b₁ S ζ η A Z K : ℝ} {j : ℕ}

def bandScale (d : ℕ) (b : ℝ) : ℝ := 1+embeddingConst d b
lemma bandScale_pos : 0 < bandScale d b :=
  add_pos_of_pos_of_nonneg zero_lt_one (embeddingConst_nonneg _ _)

def decayCost (M : Model d) (b A : ℝ) :=
  A * ((bandScale d b)^M.k + (bandScale d b)^(M.k-M.θ))

lemma decayCost_pos (M : Model d) (b : ℝ) (ha : 0 < A) : 0 < M.decayCost b A := by
  have h := bandScale_pos (d := d) (b := b)
  unfold decayCost
  positivity

theorem BandTame.project (h : M.BandTame S (bandScale d b * Z) K F D)
    (hd : BandDecay P b S M.θ e A) (hj : 1 ≤ j) (hu : HBound b 0 u Z) (hv : Acts F u v) :
    ‖P.project j v - df D u (P.project j u)‖ ≤
      M.decayCost b A * K * Z^M.p * freq j^(-e) := by
  have hz := hu.nonneg
  have hx := bandScale_pos (d := d) (b := b)
  have he := hd hj h.1 h.2 hu
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hz) hv
  refine he.trans_eq ?_
  have hk : 0 ≤ M.k-M.θ := sub_nonneg.mpr (min_le_left _ _)
  have h1 : Z^M.p = Z^M.k*Z := by
    rw [show M.p = M.k+1 by unfold k; ring,
      Real.rpow_add_of_nonneg hz M.k_pos.le zero_le_one,rpow_one]
  have h2 : Z^(M.k-M.θ)*Z^M.θ = Z^M.k := by
    rw [← Real.rpow_add_of_nonneg hz hk M.θ_pos.le,sub_add_cancel]
  rw [mul_rpow hx.le hz,mul_rpow hx.le hz,h1,decayCost,
    ← mul_assoc K ((bandScale d b)^(M.k-M.θ)) (Z^(M.k-M.θ)),
    mul_assoc (K * (bandScale d b)^(M.k-M.θ)),h2]
  ring

theorem BandParameters.power_estimate (h : M.BandParameters s b₁ b S γ ζ η)
    (P : SquarePartition d) (hh : ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 ≤ L → M.BandTame S L K F D) :
    ∃ B : ℝ, 0 < B ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {Z : ℝ} {u v : CField d},
      HBound b 0 u Z → Acts F u v →
      ‖P.project j v - df D u (P.project j u)‖ ≤ B * Z^M.p * freq j^(-(s+4*η)) := by
  obtain ⟨A,ha,hA⟩ := h.decay P
  obtain ⟨K,hk,hK⟩ := hh
  refine ⟨_,mul_pos (M.decayCost_pos b ha) hk,?_⟩
  intro j hj Z u v hu hv
  exact (hK _ (mul_nonneg bandScale_pos.le hu.nonneg)).project hA hj hu hv

end Model
end FLRW
