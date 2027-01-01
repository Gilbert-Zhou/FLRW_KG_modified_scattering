import FLRW.Graph.Shear
import FLRW.Squares.Mix

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}

lemma radial_le_Y (M : Model d) (P : SquarePartition d) (h : Bounded W) (j : ℕ) :
    ‖M.radialBands P W j‖ ≤ M.p*supNorm W^M.k*‖M.Y P W j‖ :=
  M.radial_norm h _ _

lemma radial_finite (h : Bounded W) (hy : BandFinite s r (M.Y P W)) :
    BandFinite s r (M.radialBands P W) :=
  hy.dominated (fun j _ => M.radial_le_Y P h j)

lemma transition_log (M : Model d) (j : ℕ) :
    logScale j = 1+(M.σ/2)*M.transition j := by
  rw [logScale,transition_eq]
  have := M.σ_pos
  field_simp

def radialCost (M : Model d) := (M.σ/2)/M.shearRatio
lemma radialCost_pos (M : Model d) : 0 < M.radialCost :=
  div_pos (half_pos M.σ_pos) M.shearRatio_pos

lemma log_radial (M : Model d) (P : SquarePartition d) (h : Bounded W) (j : ℕ) :
    logScale j*‖M.radialBands P W j‖ ≤
      (M.p*supNorm W^M.k + M.radialCost)*‖M.Y P W j‖ + M.radialCost*‖P.project j W‖ := by
  have he := mul_le_mul_of_nonneg_left (M.Y_shear P h j).2 M.radialCost_pos.le
  have hc : M.radialCost*M.shearRatio = M.σ/2 :=
    div_mul_cancel₀ _ M.shearRatio_pos.ne'
  rw [M.transition_log]
  rw [← hc]
  linarith only [he,M.radial_le_Y P h j]

lemma transition_upper (M : Model d) (j : ℕ) :
    M.transition j ≤ (2/M.σ)*logScale j := by
  rw [transition_eq,logScale]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (div_nonneg (by norm_num) M.σ_pos.le)

theorem Y_iff_radial (M : Model d) (P : SquarePartition d)
    (h : Bounded W) (hw : InH s r W) :
    BandFinite s r (M.Y P W) ↔ BandFinite s (r+1) (M.radialBands P W) := by
  have hf := P.plancherel.mp hw
  constructor
  · intro hy
    refine hy.mix (C:=M.p*supNorm W^M.k + M.radialCost) (D:=M.radialCost) hf ?_
    intro j hj
    have ht := mul_le_mul_of_nonneg_left (M.log_radial P h j) (bandWeight_pos s r j).le
    simp only [bandValue,bandWeight_next,bands]
    linarith only [ht]
  intro hm
  refine hf.mix (C:=1) (D:=2/M.σ*M.shearRatio) hm ?_
  intro j hj
  have hh := (M.Y_shear P h j).1.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (M.transition_upper j)
      M.shearRatio_pos.le) (norm_nonneg _)))
  have ht := mul_le_mul_of_nonneg_left hh (bandWeight_pos s r j).le
  simp only [bandValue,bandWeight_next,bands]
  linarith only [ht]

end FLRW.Model
