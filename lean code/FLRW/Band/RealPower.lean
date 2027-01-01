import FLRW.Band.Orthogonal

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x v w : RField d}

lemma powerD_real (M : Model d) (x y : ℝ) :
    M.powerD x y = ↑(M.p * |x|^M.k * y) := by
  have he : M.polarPower ∘ Complex.ofRealCLM = Complex.ofRealCLM ∘ M.N := by
    funext z
    rw [Function.comp_apply,Function.comp_apply,Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply,polarPower,Complex.norm_real,Real.norm_eq_abs,N,
      Complex.real_smul,Complex.ofReal_mul]
  have h1 := (M.polarPower_deriv (x:ℂ)).comp x Complex.ofRealCLM.hasFDerivAt
  change M.polarPower ∘ Complex.ofReal = Complex.ofRealCLM ∘ M.N at he
  rw [he] at h1
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x (M.N_deriv x).hasFDerivAt
  have h3 := DFunLike.congr_fun (h1.unique h2) y
  simpa only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul,mul_comm y] using h3

def DN (M : Model d) (x v : RField d) : RField d :=
  realPart (df M.powerD (complexify x) (complexify v))

theorem DN_ae (M : Model d) (hx : Bounded x) (v : RField d) :
    (M.DN x v : Space d → ℝ) =ᵐ[volume] fun y => M.p * |x y|^M.k * v y := by
  filter_upwards [df_ae M.powerD_cont hx.complexify.1 (complexify v),
    complexify_ae x,complexify_ae v,realPart_ae (df M.powerD (complexify x) (complexify v))]
    with y h1 h2 h3 h4
  rw [DN,h4,h1,h2,h3,M.powerD_real,Complex.ofReal_re]

lemma DN_eq (M : Model d) (hx : Bounded x) (v : RField d) :
    complexify (M.DN x v) = df M.powerD (complexify x) (complexify v) := by
  apply Lp.ext
  filter_upwards [df_ae M.powerD_cont hx.complexify.1 (complexify v),
    complexify_ae x,complexify_ae v,M.DN_ae hx v,complexify_ae (M.DN x v)] with y h1 h2 h3 h4 h5
  rw [h5,h4,h1,h2,h3,M.powerD_real]

theorem DN_bound (M : Model d) (hx : Bounded x) (hL : supNorm x ≤ L) (v : RField d) :
    ‖M.DN x v‖ ≤ M.p * L^M.k * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [M.DN_ae hx v,hx.ae_le] with y h1 h2
  have hp := M.p_pos
  rw [h1,norm_mul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) ((Real.norm_eq_abs _).ge.trans (h2.trans hL)) M.k_pos.le)
    hp.le) (norm_nonneg _)

end FLRW.Model
