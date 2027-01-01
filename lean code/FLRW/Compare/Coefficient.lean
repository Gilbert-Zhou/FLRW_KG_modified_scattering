import FLRW.Compare.Windows

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}
open Radial

def coeffRate (M : Model d) (U : LowConstants) := min 1 (M.θ*U.rate)

lemma coeffRate_pos (M : Model d) (U : LowConstants) : 0 < M.coeffRate U :=
  lt_min zero_lt_one (mul_pos M.θ_pos U.rate_pos)
lemma coeffRate_le (M : Model d) (U : LowConstants) : M.coeffRate U ≤ 1 := min_le_left _ _

structure CoeffEstimate (M : Model d) (U : LowConstants) (C : ℝ) : Prop where
  pos : 0 < C
  estimate : ∀ {δ y : ℝ}, 0 ≤ δ → 0 ≤ y → ∀ {v w : ℝ},
    |v| ≤ U.radius*δ → |w| ≤ U.radius*δ → |v-w| ≤ U.tr*δ*exp (-U.rate*y) →
    |M.p * |v|^M.k - M.p * |w|^M.k| ≤ C*δ^M.k*exp (-M.coeffRate U*y)

theorem coefficient (M : Model d) (U : LowConstants) : ∃ C, M.CoeffEstimate U C := by
  obtain ⟨D,hd,hD⟩ := radius_holder M.θ_pos (min_le_right _ _) (min_le_left _ _)
  have h0 := zero_lt_one.trans_le hd
  have hr := U.radius_pos
  have ht := U.tr_pos
  have hp := M.p_pos
  let K := M.p*(D*2^(M.k-M.θ)*U.radius^(M.k-M.θ)*U.tr^M.θ)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro δ y hδ hy v w hv hw he
  have hx := (radius_hom M.k).disc hD M.θ_pos h0.le (mul_nonneg hr.le hδ)
    (z:=(v:ℂ)) (w:=(w:ℂ)) (by simpa using hv) (by simpa using hw)
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hx
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  have hb := hx.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) he M.θ_pos.le) (by positivity))
  refine (mul_le_mul_of_nonneg_left hb hp.le).trans ?_
  have ht1 : exp (-U.rate*y*M.θ) ≤ exp (-M.coeffRate U*y) := by
    apply Real.exp_le_exp.mpr
    have h1 : M.coeffRate U ≤ M.θ*U.rate := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h1 hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ K*δ^M.k))
  rw [mul_rpow hr.le hδ,mul_rpow (by positivity : 0 ≤ U.tr*δ) (exp_pos _).le,
    mul_rpow ht.le hδ,rpow_def_of_pos (exp_pos _),log_exp]
  have hd' : δ^(M.k-M.θ)*δ^M.θ = δ^M.k := by
    rw [← rpow_add_of_nonneg hδ (show 0 ≤ M.k-M.θ from sub_nonneg.mpr (min_le_left _ _)) M.θ_pos.le,sub_add_cancel]
  unfold K
  conv_rhs => rw [← hd']
  exact le_of_eq (by ring)

end FLRW.Model
