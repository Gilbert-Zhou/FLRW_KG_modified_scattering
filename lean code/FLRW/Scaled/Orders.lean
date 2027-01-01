import FLRW.Scaled.Tail

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}

lemma piece_idem {E : Set (Space d)} (hE : MeasurableSet E) (u : CField d) :
    spectralPiece E (spectralPiece E u) = spectralPiece E u := by
  apply FT.injective
  apply Lp.ext
  filter_upwards [piece_ae hE (spectralPiece E u),piece_ae hE u] with ξ h1 h2
  rw [h1]
  by_cases he : ξ ∈ E
  · rw [indicator_of_mem he]
  rw [h2,indicator_of_notMem he,indicator_of_notMem he]

lemma outer_compare (hr : 1 ≤ R) (hy : 1 ≤ y) (hu : InH s r u)
    (hc : 0 < C) (h : ∀ {ξ : Space d}, y ≤ bracket ξ → bWeight μ r' y ξ ≤ C*bWeight s r y ξ) :
    hNorm μ r' (spectralPiece (innerBall d (R*y))ᶜ u) / growthFactor μ r' y ≤
      C*(hNorm s r (spectralPiece (innerBall d (R*y))ᶜ u) / growthFactor s r y) := by
  have hm := (ball_meas d (R*y)).compl
  have hp := growth_pos hy μ r'
  have hq := growth_pos hy s r
  have h1 := (piece_bound hm hu).1
  have h2 : HBound μ r' (spectralPiece (innerBall d (R*y))ᶜ (spectralPiece (innerBall d (R*y))ᶜ u))
      (C*growthFactor μ r' y/growthFactor s r y*hNorm s r (spectralPiece (innerBall d (R*y))ᶜ u)) := by
    refine piece_compare hm h1 (by positivity) ?_
    intro ξ hξ
    have hx := (lt_of_not_ge (show ¬ ‖ξ‖ ≤ R*y from hξ)).le
    have hh := h (ξ:=ξ) (((le_mul_of_one_le_left (zero_le_one.trans hy) hr).trans hx).trans
      (norm_le_bracket ξ))
    rw [bWeight,bWeight,div_le_iff₀ hp] at hh
    exact hh.trans_eq (by ring)
  rw [piece_idem hm] at h2
  exact (div_le_iff₀ hp).mpr (h2.2.trans_eq (by ring))

lemma HighTail.orders (h : HighTail s r a) (ho : Orders s r μ r')
    (ha : ∀ y ≥ (1:ℝ), InH s r (a y)) : HighTail μ r' a := by
  obtain ⟨C,hc,hC⟩ := ho.high (d:=d)
  intro ε hε
  filter_upwards [eventually_ge_atTop (1:ℝ),h _ (div_pos hε hc)] with R hr hh
  filter_upwards [eventually_ge_atTop (1:ℝ),hh] with y hy ht
  exact (outer_compare hr hy (ha y hy) hc (fun hx => hC hy hx)).trans
    ((le_div_iff₀' hc).mp ht)

def LowTail (s r : ℝ) (a : Amplitude d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ᶠ y : ℝ in atTop,
    hNorm s r (clip (y/R) (a y)) / growthFactor s r y ≤ ε

lemma inner_weight (hμ : 0 < μ) (r : ℝ) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 < ρ ∧ ∀ {R y : ℝ} {ξ : Space d}, 2 ≤ R → R ≤ y →
    ‖ξ‖ ≤ y/R → weight μ r ξ ≤ D*R^(-ρ)*growthFactor μ r y := by
  obtain ⟨C,hc,hC⟩ := Dyadic.lower (half_lt_self hμ) r
  let b := μ/2
  have hb : 0 < b := half_pos hμ
  refine ⟨C*2^b,b,by positivity,hb,?_⟩
  intro R y ξ hR hy hx
  have hr : 0 < R := by linarith
  have h1 : bracket ξ ≤ 2*(y/R) := by
    linarith only [bracket_le_add ξ,hx,(one_le_div hr).mpr hy]
  have h2 : R/2 ≤ y/bracket ξ := by
    rw [le_div_iff₀ (bracket_pos ξ)]
    have hh := (le_div_iff₀ hr).mp (show bracket ξ/2 ≤ y/R by linarith only [h1])
    linarith only [hh]
  have h3 := (one_le_div (bracket_pos ξ)).mp (show 1 ≤ y/bracket ξ by linarith)
  refine (hC (bracket ξ) y (one_le_bracket _) h3).trans (mul_le_mul_of_nonneg_right
    ?_ (growth_pos (by linarith) _ _).le)
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity : 0 < R/2)
    h2 (neg_nonpos.mpr hb.le)) hc.le).trans_eq ?_
  rw [div_rpow hr.le (by norm_num : (0:ℝ) ≤ 2),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  ring

end FLRW.Model
