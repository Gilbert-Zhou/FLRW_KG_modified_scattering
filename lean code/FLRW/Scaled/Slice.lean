import FLRW.Moving.Top
import FLRW.Composition.Band

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}
variable {E F : Set (Space d)}

def spectralPiece (E : Set (Space d)) : COp d :=
  fm (E.indicator (fun _ => 1))

lemma piece_ae (hE : MeasurableSet E) (u : CField d) :
    (FT (spectralPiece E u) : Space d → ℂ) =ᵐ[volume] E.indicator (FT u) := by
  have h : MultBound (E.indicator (fun _ => (1:ℂ))) 1 := by
    refine ⟨aestronglyMeasurable_const.indicator hE,?_⟩
    filter_upwards with ξ
    rw [Set.indicator];split <;> simp
  filter_upwards [h.fm_ae u] with ξ hx
  rw [spectralPiece,hx,Set.indicator,Set.indicator];split <;> simp

lemma piece_compare (hE : MeasurableSet E) (hu : InH s r u) (hc : 0 ≤ C)
    (h : ∀ ξ ∈ E, weight b r' ξ ≤ C*weight s r ξ) :
    HBound b r' (spectralPiece E u) (C*hNorm s r u) := by
  refine hBound_of_fourier hu hc ?_
  filter_upwards [piece_ae hE u] with ξ hx
  rw [hx]
  by_cases he : ξ ∈ E
  · rw [indicator_of_mem he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h ξ he) (norm_nonneg _)
  rw [indicator_of_notMem he,norm_zero,mul_zero]
  exact mul_nonneg hc (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))

lemma piece_bound (hE : MeasurableSet E) (hu : InH s r u) :
    HBound s r (spectralPiece E u) (hNorm s r u) := by
  simpa only [one_mul] using piece_compare hE hu zero_le_one
    (b:=s) (r':=r) (fun ξ _ => (one_mul _).symm.le)

lemma piece_compl (hE : MeasurableSet E) (u : CField d) :
    u-spectralPiece E u = spectralPiece Eᶜ u := by
  apply FT.injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [piece_ae hE u,piece_ae hE.compl u,Lp.coeFn_sub (FT u)
    (FT (spectralPiece E u))] with ξ h1 h2 h3
  rw [h3,Pi.sub_apply,h1,h2]
  by_cases h : ξ ∈ E <;> simp [h]

def innerBall (d : ℕ) (R : ℝ) := {ξ : Space d | ‖ξ‖ ≤ R}
lemma ball_meas (d : ℕ) (R : ℝ) : MeasurableSet (innerBall d R) :=
  (isClosed_le continuous_norm continuous_const).measurableSet

def clip (R : ℝ) (u : CField d) := spectralPiece (innerBall d R) u

lemma clip_support (R : ℝ) (u : CField d) : InBall R (clip R u) := by
  filter_upwards [piece_ae (ball_meas d R) u] with ξ h ht
  exact h.trans (indicator_of_notMem (show ξ ∉ innerBall d R from not_le.mpr ht) _)

lemma clip_bound (R : ℝ) (hu : InH b 0 u) : HBound b 0 (clip R u) (hNorm b 0 u) :=
  piece_bound (ball_meas d R) hu

lemma clip_error (hr : 0 < R) (hb : 0 ≤ b) (hu : InH b 0 u) :
    ‖u-clip R u‖ ≤ R^(-b)*hNorm b 0 u := by
  rw [clip,piece_compl (ball_meas _ _),← hNorm_basic]
  refine (piece_compare (ball_meas d R).compl hu (rpow_nonneg hr.le (-b)) ?_).2
  intro ξ hξ
  have hle := (lt_of_not_ge (show ¬‖ξ‖ ≤ R from hξ)).le.trans (norm_le_bracket ξ)
  rw [weight_basic,weight_noLog,rpow_neg hr.le,one_le_inv_mul₀ (rpow_pos_of_pos hr _)]
  exact rpow_le_rpow hr.le hle hb

end FLRW.Model
