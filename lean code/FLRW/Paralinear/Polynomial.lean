import FLRW.Paralinear.Estimates

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace Model
variable (M : Model d) {t X δ A B R s η : ℝ} {j : ℕ}

def paraOrder := 1+(1+3*M.k)*3+3*M.p

lemma paraOrder_pos : 0 < M.paraOrder := by
  have h := M.k_pos
  have h' := M.p_pos
  unfold paraOrder
  positivity

lemma paraScale (hX : 1 ≤ X) (ha : 0 ≤ A) (hd : 0 ≤ δ) :
    (A*δ*X^3)^M.p = A^M.p*δ^M.p*X^(3*M.p) := by
  have hx := zero_lt_one.trans_le hX
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow ha hd,
    rpow_mul hx.le 3 M.p,rpow_ofNat]

lemma paraStretch (ht : |t| ≤ X) (hX : 1 ≤ X) (ha : 0 ≤ A) (hd : 0 ≤ δ)
    (hB : δ ≤ B) (hr : 0 ≤ R) :
    1+|t| * (R*(A*δ*X^3))^M.k ≤ (1+(R*A*B)^M.k)*X^(1+3*M.k) := by
  have hx := zero_lt_one.trans_le hX
  have hb := hd.trans hB
  have hk := M.k_pos
  have he : R*(A*δ*X^3) ≤ R*A*B*X^3 := by
    rw [← mul_assoc,← mul_assoc]
    gcongr
  rw [add_mul,one_mul]
  refine add_le_add (one_le_rpow hX (by positivity)) ?_
  refine (mul_le_mul ht (rpow_le_rpow (by positivity) he hk.le) (by positivity) hx.le).trans_eq ?_
  rw [mul_rpow (by positivity : 0 ≤ R*A*B) (by positivity),rpow_add hx,rpow_one,
    rpow_mul hx.le 3 M.k,rpow_ofNat]
  ring

lemma para_rot (ht : |t| ≤ X) (hX : 1 ≤ X) (ha : 0 ≤ A) (hd : 0 ≤ δ)
    (hB : δ ≤ B) (hr : 0 ≤ R) (hc : 0 ≤ C) :
    C * |t| * (1+|t| * (R*(A*δ*X^3))^M.k)^3 * (A*δ*X^3)^M.p ≤
    (C*(1+(R*A*B)^M.k)^3*A^M.p) * δ^M.p * X^M.paraOrder := by
  have hx := zero_lt_one.trans_le hX
  have hb := hd.trans hB
  have he := M.paraStretch ht hX ha hd hB hr
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ht hc)
    (pow_le_pow_left₀ (by positivity) he 3) (by positivity) (by positivity))
      (show 0 ≤ (A*δ*X^3)^M.p by positivity)).trans_eq ?_
  rw [M.paraScale hX ha hd,mul_pow,paraOrder,rpow_add hx _ (3*M.p),rpow_add hx 1 ((1+3*M.k)*3),rpow_one,
    rpow_mul hx.le (1+3*M.k),rpow_ofNat]
  ring

lemma para_power (hX : 1 ≤ X) (ha : 0 ≤ A) (hd : 0 ≤ δ) (hc : 0 ≤ C) :
    C * (A*δ*X^3)^M.p ≤ C*A^M.p * δ^M.p * X^M.paraOrder := by
  have hk := M.k_pos
  have hn : 3*M.p ≤ M.paraOrder := le_add_of_nonneg_left (by positivity)
  rw [M.paraScale hX ha hd,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX hn) (by positivity)

end Model
end FLRW
