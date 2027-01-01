import FLRW.Window.Slide

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}

lemma slideRate_eq (M : Model d) (j : ℕ) (y : ℝ) (u : CField d) :
    M.slideRate j y u =
      M.oscScale j y • (Complex.I • M.freqOp j y (M.slide j y u)) := by
  apply FT.injective
  apply Lp.ext
  unfold slideRate freqOp slide
  rw [asReal_apply,asReal_apply,asReal_apply,FT_real_smul,map_smul]
  let v := fm (M.slideSymbol j y) u
  let w := fm (M.omegaSymbol j y) v
  filter_upwards [(M.slideTangent_bound j y).fm_ae u,
    (M.omegaSymbol_bound j y).fm_ae v,(M.slideSymbol_bound j y).fm_ae u,
    Lp.coeFn_smul Complex.I (FT w),Lp.coeFn_smul (M.oscScale j y) (Complex.I • FT w)]
    with ξ h1 h2 h3 h4 h5
  change _ = (M.oscScale j y • Complex.I • FT w : CField d) ξ
  rw [h1,h5,Pi.smul_apply,h4,Pi.smul_apply]
  unfold w
  rw [h2]
  unfold v
  rw [h3,slideTangent,detune,omegaSymbol,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
  ring

def movingBand (M : Model d) (P : SquarePartition d) (a : Amplitude d) (j : ℕ) (y : ℝ) :=
  M.slide j y (zPath P a j y)

def movingSource (M : Model d) (P : SquarePartition d) (a : Amplitude d) (j : ℕ) (y : ℝ) :=
  M.slide j y (M.zSlope P a j y)

lemma movingBand_norm (M : Model d) (P : SquarePartition d) (a : Amplitude d) (j : ℕ) (y : ℝ) :
    ‖M.movingBand P a j y‖ = ‖zPath P a j y‖ := M.slide_isometry _ _ _

lemma LowBounds.moving_deriv (h : M.LowBounds b U δ a W) (P : SquarePartition d)
    (j : ℕ) (hy : 0 < y) : HasDerivAt (M.movingBand P a j)
      (M.oscScale j y • (Complex.I • M.freqOp j y (M.movingBand P a j y)) +
        M.movingSource P a j y) y := by
  have ht := (M.slide_deriv j y).clm_apply (h.z_deriv P j hy)
  rw [M.slideRate_eq] at ht
  exact ht

end FLRW.Model
