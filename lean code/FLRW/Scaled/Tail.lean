import FLRW.Scaled.Weights

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}

def HighTail (s r : ℝ) (a : Amplitude d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ᶠ y : ℝ in atTop,
    hNorm s r (spectralPiece (innerBall d (R*y))ᶜ (a y)) / growthFactor s r y ≤ ε

lemma outer_weight (hS : s < S) (r : ℝ) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 < ρ ∧ ∀ {R y : ℝ} {ξ : Space d}, 1 ≤ R → 1 ≤ y →
    R*y ≤ ‖ξ‖ → weight s r ξ ≤ D*R^(-ρ)*growthFactor s r y / y^S * weight S 0 ξ := by
  obtain ⟨α,hα,hα'⟩ := exists_between hS
  obtain ⟨D,hd,hD⟩ := Dyadic.upper hα r
  refine ⟨D,S-α,hd,sub_pos.mpr hα',?_⟩
  intro R y ξ hR hy hx
  have hy' := zero_lt_one.trans_le hy
  have hR' := zero_lt_one.trans_le hR
  have hp := bracket_pos ξ
  have hx' := hx.trans (norm_le_bracket ξ)
  have hx1 := (le_mul_of_one_le_left hy'.le hR).trans hx'
  have he := hD y (bracket ξ) hy hx1
  have ht : (bracket ξ/y)^α ≤ R^(-(S-α))*(bracket ξ/y)^S := by
    have hh := rpow_le_rpow_of_nonpos hR' ((le_div_iff₀ hy').mpr hx')
      (neg_nonpos.mpr (sub_nonneg.mpr hα'.le))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh
      (rpow_nonneg (by positivity) S))
    rw [← rpow_add (by positivity : 0 < bracket ξ/y),show -(S-α)+S = α by ring]
  refine he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hd.le)
    (Dyadic.W_pos hy s r).le).trans_eq ?_)
  rw [weight_noLog,div_rpow hp.le hy'.le]
  change D*(R^(-(S-α))*(bracket ξ^S/y^S))*growthFactor s r y = _
  ring

lemma SmoothApprox.high (h : SmoothApprox s r a) : HighTail s r a := by
  obtain ⟨S,α,C,L,f,hS,hα,hc,hl,hf⟩ := h
  obtain ⟨D,ρ,hd,hρ,hD⟩ := outer_weight hS r (d:=d)
  intro ε hε
  have ht := (tendsto_rpow_neg_atTop hρ).const_mul (D*C)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds (half_pos hε))]
    with R hr hR
  filter_upwards [eventually_ge_atTop (1:ℝ),(below_growth hα s r L).eventually
    (gt_mem_nhds (half_pos hε))] with y hy hY
  have hp := growth_pos hy s r
  have hy' := zero_lt_one.trans_le hy
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨h1,h2⟩ := hf y hy
  have hm := (ball_meas d (R*y)).compl
  have h3 := (piece_bound hm h2.1).mono h2.2
  have h4 := piece_compare (b:=s) (r':=r) hm h1.1
    (show 0 ≤ D*R^(-ρ)*growthFactor s r y / y^S by positivity)
    (fun ξ hξ => hD hr hy (lt_of_not_ge (show ¬ ‖ξ‖ ≤ R*y from hξ)).le)
  have h5 := h4.mono (mul_le_mul_of_nonneg_left h1.2 (by positivity))
  have h6 := (h3.add h5).2
  rw [map_sub,sub_add_cancel] at h6
  refine (div_le_div_of_nonneg_right h6 hp.le).trans ?_
  rw [add_div]
  have e : (D*R^(-ρ)*growthFactor s r y/y^S*(C*y^S))/growthFactor s r y =
      D*C*R^(-ρ) := by field_simp
  rw [e]
  change D*C*R^(-ρ) < ε/2 at hR
  change L*y^(s-α)/growthFactor s r y < ε/2 at hY
  linarith only [hR,hY]

end FLRW.Model
