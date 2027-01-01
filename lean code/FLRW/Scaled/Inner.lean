import FLRW.Scaled.Orders

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}

lemma LowBounds.mass_bound (h : M.LowBounds b U δ a W) (hy : 0 ≤ y) :
    ‖a y‖ ≤ U.err+‖W‖ := by
  have hm := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr U.decay_pos.le) hy)
  have hh := (h.error y hy).trans (mul_le_of_le_one_right
    (mul_nonneg U.err_pos.le (rpow_nonneg h.nonneg M.p)) hm)
  refine (norm_le_norm_sub_add _ (M.R y W)).trans (add_le_add ?_ (M.R_norm y W).le)
  exact hh.trans (mul_le_of_le_one_right U.err_pos.le (rpow_le_one h.nonneg h.unit M.p_pos.le))

lemma low_of_bounded (hμ : 0 < μ) (hc : 0 ≤ C) (ha : ∀ y ≥ (1:ℝ), ‖a y‖ ≤ C)
    (r : ℝ) : LowTail μ r a := by
  obtain ⟨D,ρ,hd,hρ,hD⟩ := inner_weight hμ r (d:=d)
  intro ε hε
  have ht := (tendsto_rpow_neg_atTop hρ).const_mul (D*C)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually (gt_mem_nhds hε)] with R hr hR
  filter_upwards [eventually_ge_atTop R] with y hy
  have hy' : 1 ≤ y := by linarith
  have hp := growth_pos hy' μ r
  have hr' : 0 < R := by linarith
  have h1 := piece_compare (b:=μ) (r':=r) (ball_meas d (y/R)) (inH_basic (a y))
    (show 0 ≤ D*R^(-ρ)*growthFactor μ r y by positivity)
    (fun ξ hξ => by rw [weight_basic,mul_one]; exact hD hr hy hξ)
  rw [hNorm_basic] at h1
  change D*C*R^(-ρ) < ε at hR
  refine (div_le_iff₀ hp).mpr (h1.2.trans ?_)
  refine (mul_le_mul_of_nonneg_left (ha y hy') (by positivity :
    0 ≤ D*R^(-ρ)*growthFactor μ r y)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hR.le hp.le)

def bDensity (s r y : ℝ) (u : CField d) (ξ : Space d) :=
  bWeight s r y ξ ^ 2 * ‖FT u ξ‖^2

lemma bDensity_nonneg (s r y : ℝ) (u : CField d) (ξ : Space d) :
    0 ≤ bDensity s r y u ξ := mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma bDensity_eq (s r y : ℝ) (u : CField d) (ξ : Space d) :
    bDensity s r y u ξ = hDensity s r u ξ / growthFactor s r y ^ 2 := by
  rw [bDensity,bWeight,hDensity,div_pow];ring

lemma bDensity_integrable (hu : InH s r u) (y : ℝ) : Integrable (bDensity s r y u) := by
  simp_rw [show bDensity s r y u = fun ξ => hDensity s r u ξ/growthFactor s r y^2 from
    funext (bDensity_eq s r y u)]
  exact hu.integrable_density.div_const _

lemma bDensity_mass (hu : InH s r u) (y : ℝ) :
    (∫ ξ, bDensity s r y u ξ) = (hNorm s r u / growthFactor s r y)^2 := by
  simp_rw [bDensity_eq]
  rw [integral_div,div_pow,hNorm_sq hu]

lemma bDensity_set {E : Set (Space d)} (hE : MeasurableSet E) (hu : InH s r u) (y : ℝ) :
    (∫ ξ in E, bDensity s r y u ξ) =
      (hNorm s r (spectralPiece E u) / growthFactor s r y)^2 := by
  rw [← bDensity_mass (piece_bound hE hu).1,← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [piece_ae hE u] with ξ hx
  by_cases he : ξ ∈ E
  · simp only [indicator_of_mem he,bDensity,hx]
  simp [indicator_of_notMem he,bDensity,hx]

end FLRW.Model
