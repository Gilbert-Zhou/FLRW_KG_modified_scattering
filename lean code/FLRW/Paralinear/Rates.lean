import FLRW.Paralinear.Raw

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace Paralinear
variable {n ζ S e A Z X R : ℝ}

lemma three_powers (hn : 1 ≤ n) (hz : 0 ≤ ζ) (hg : 0 ≤ τ*θ)
    (h1 : e ≤ (1-ζ)*b+ζ*S) (h2 : e ≤ (1-ζ)*(b+τ*θ)) :
    let R := n^(1-ζ)
    n^(-S) * R^(S-b) ≤ n^(-e) ∧ n^(-(τ*θ)) * R^(-b) ≤ n^(-e) ∧
      (R^(-τ))^θ * R^(-b) ≤ n^(-e) := by
  dsimp only
  have hp := zero_lt_one.trans_le hn
  rw [← rpow_mul hp.le,← rpow_mul hp.le,← rpow_mul hp.le,← rpow_mul hp.le,
    ← rpow_add hp,← rpow_add hp,← rpow_add hp]
  refine ⟨rpow_le_rpow_of_exponent_le hn ?_,rpow_le_rpow_of_exponent_le hn ?_,
    rpow_le_rpow_of_exponent_le hn ?_⟩
  · linarith
  · linarith [mul_nonneg hz hg]
  · linarith

def c₁ (S b : ℝ) : ℝ := 2*2^S*2^(S-b)
def c₂ (X θ A : ℝ) := A*(2*X)^θ
def c₃ (X θ : ℝ) := 2*X^θ

lemma combine (hn : 0 < n) (hr : 0 < R) (ha : 0 ≤ A) (hx : 0 ≤ X) (hz : 0 ≤ Z)
    (hc : 0 ≤ C) (hh : 0 ≤ H)
    (h1 : n^(-S) * R^(S-b) ≤ n^(-e)) (h2 : n^(-(τ*θ)) * R^(-b) ≤ n^(-e))
    (h3 : (R^(-τ))^θ * R^(-b) ≤ n^(-e)) :
    2 * (2^S * n^(-S) * C * (2^(S-b) * R^(S-b) * Z)) +
      A * n^(-(τ*θ)) * (H * (2*X*Z)^θ) * (R^(-b) * Z) +
      2*(H*(X*(R^(-τ)*Z))^θ*(R^(-b)*Z)) ≤
    (c₁ S b + c₂ X θ A + c₃ X θ) * (C+H*Z^θ) * Z * n^(-e) := by
  have k1 : 0 ≤ c₁ S b := by unfold c₁; positivity
  have k2 : 0 ≤ c₂ X θ A := by unfold c₂; positivity
  have k3 : 0 ≤ c₃ X θ := by unfold c₃; positivity
  have hC : C ≤ C+H*Z^θ := le_add_of_nonneg_right (by positivity)
  have hH : H*Z^θ ≤ C+H*Z^θ := le_add_of_nonneg_left hc
  have b1 := mul_le_mul_of_nonneg_left (mul_le_mul hC h1 (by positivity) (by positivity))
    (mul_nonneg k1 hz)
  have b2 := mul_le_mul_of_nonneg_left (mul_le_mul hH h2 (by positivity) (by positivity))
    (mul_nonneg k2 hz)
  have b3 := mul_le_mul_of_nonneg_left (mul_le_mul hH h3 (by positivity) (by positivity))
    (mul_nonneg k3 hz)
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add b1 b2) b3).trans_eq ?_)
  · rw [Real.mul_rpow (by positivity : 0 ≤ 2*X) hz,
      Real.mul_rpow hx (by positivity),Real.mul_rpow (rpow_nonneg hr.le (-τ)) hz]
    unfold c₁ c₂ c₃
    ring
  · ring

end Paralinear
end FLRW
