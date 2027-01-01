import FLRW.Dyadic.Series

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Dyadic
variable {d : ℕ}

lemma cut_cont (a : ℝ) (j : ℕ) :
    Continuous (fun ξ : Space d => cut a j (bracket ξ)) :=
  continuous_const.min ((continuous_bracket.div_const _).rpow_const
    fun ξ => Or.inl (div_pos (bracket_pos ξ) (freq_pos j)).ne')

lemma cut_bound (d : ℕ) (a : ℝ) (j : ℕ) :
    MultBound (fun ξ : Space d => (cut a j (bracket ξ) : ℂ)) 1 := by
  refine ⟨(Complex.continuous_ofReal.comp (cut_cont _ _)).aestronglyMeasurable,?_⟩
  filter_upwards with ξ
  rw [Complex.norm_real,Real.norm_of_nonneg (cut_nn (bracket_pos _).le _ _)]
  exact cut_le _ _ _

def damp (a : ℝ) (j : ℕ) (u : CField d) : CField d := (cut_bound d a j).act (FT u)

lemma damp_ae (a : ℝ) (j : ℕ) (u : CField d) :
    ∀ᵐ ξ ∂volume, damp a j u ξ = (cut a j (bracket ξ) : ℂ) * FT u ξ :=
  (cut_bound _ _ _).ae _

lemma damp_norm_ae (a : ℝ) (j : ℕ) (u : CField d) :
    ∀ᵐ ξ ∂volume, ‖damp a j u ξ‖ = cut a j (bracket ξ) * ‖FT u ξ‖ := by
  filter_upwards [damp_ae a j u] with ξ he
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cut_nn (bracket_pos _).le _ _)]

lemma damp_norm (a : ℝ) (j : ℕ) (u : CField d) : ‖damp a j u‖ ≤ ‖u‖ := by
  rw [← FT.norm_map u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [damp_norm_ae a j u] with ξ he
  rw [he]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut_le _ _ _)

lemma damp_sub (a : ℝ) (j : ℕ) (u v : CField d) :
    damp a j (u-v) = damp a j u - damp a j v := by
  apply Lp.ext
  filter_upwards [damp_ae a j (u-v),damp_ae a j u,damp_ae a j v,Lp.coeFn_sub (FT u) (FT v),
    Lp.coeFn_sub (damp a j u) (damp a j v)] with ξ h0 h1 h2 h3 h4
  rw [h0,h4,Pi.sub_apply,h1,h2,map_sub,h3,Pi.sub_apply,mul_sub]

lemma damp_add (a : ℝ) (j : ℕ) (u v : CField d) :
    damp a j (u+v) = damp a j u + damp a j v := by
  have h := damp_sub a j (u+v) v
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

def part (s r a : ℝ) (j : ℕ) (u : CField d) := bandWeight s r j * ‖damp a j u‖

lemma part_nn (s r a : ℝ) (j : ℕ) (u : CField d) : 0 ≤ part s r a j u :=
  mul_nonneg (bandWeight_pos _ _ _).le (norm_nonneg _)

lemma part_sub (s r a : ℝ) (j : ℕ) (u v : CField d) :
    part s r a j (u-v) ≤ part s r a j u + part s r a j v := by
  rw [part,part,part,← mul_add,damp_sub]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (bandWeight_pos _ _ _).le

lemma part_self (s r a : ℝ) (j : ℕ) (u v : CField d) :
    part s r a j u ≤ part s r a j (u-v) + part s r a j v := by
  rw [part,part,part,← mul_add,damp_sub]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (bandWeight_pos _ _ _).le

end FLRW.Dyadic
