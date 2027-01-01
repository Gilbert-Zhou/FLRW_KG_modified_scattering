import FLRW.Moment.Shifted

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}

def testPair (φ : Space d → ℂ) (V : Space d → Space d) (u v : CField d) :=
  ∫ x, φ (V x) * inner ℂ (u x) (v x)

def charPair (V : Space d → Space d) (u v : CField d) (z : Space d) :=
  ∫ x, osc V z x * inner ℂ (u x) (v x)

def rescaled (y : ℝ) (ξ : Space d) := y⁻¹ • ξ

lemma charPair_eq (hv : Measurable V) (u v : CField d) (z : Space d) :
    charPair V u v z = inner ℂ u ((osc_bound hv z).act v) := by
  rw [charPair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(osc_bound hv z).ae v] with x hx
  rw [hx,← smul_eq_mul (osc _ _ _) (v x),inner_smul_right]

lemma charPair_bound (hv : Measurable V) (u v : CField d) (z : Space d) :
    ‖charPair V u v z‖ ≤ ‖u‖*‖v‖ := by
  rw [charPair_eq hv]
  have h := (osc_bound hv z).bound v
  rw [one_mul] at h
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma charPair_shift (y : ℝ) (u v : CField d) (z : Space d) :
    charPair (rescaled y) (FT u) (FT v) z = inner ℂ u (move (y⁻¹ • z) v) := by
  rw [charPair,← FT.inner_map_map u (move _ v),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [move_ft (y⁻¹ • z) v] with ξ hξ
  rw [hξ,← smul_eq_mul (phasor _),inner_smul_right,osc,rescaled,real_inner_smul_left,
    real_inner_smul_right]

lemma charPair_cont (hv : Measurable V) (u v : CField d) :
    Continuous (charPair V u v) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  unfold ContinuousAt
  simp only [show charPair V u v = fun z => inner ℂ u ((osc_bound hv z).act v) from funext (charPair_eq hv u v)]
  exact tendsto_const_nhds.inner ((osc_bound hv z).tendsto
    (g:=fun z => osc V z) (fun z => osc_bound hv z)
    (.of_forall fun x => (phasor_cont.comp
      (show Continuous (fun t => inner ℝ (V x) t) from
        continuous_const.inner continuous_id)).tendsto _) tendsto_const_nhds)

lemma pair_delta (u v w q : CField d) :
    ‖inner ℂ u v-inner ℂ w q‖ ≤ ‖u‖*‖v-q‖ + ‖u-w‖*‖q‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ u q) _).trans ?_
  rw [← inner_sub_right,← inner_sub_left]
  exact add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)

lemma rescaled_meas (y : ℝ) : Measurable (rescaled (d:=d) y) :=
  by unfold rescaled; fun_prop

theorem LowBounds.characteristics (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (hA : ∀ y ≥ (1:ℝ), ‖A y‖ ≤ C)
    (hB : Tendsto (fun y => ‖A y-B y‖) atTop (𝓝 0)) (z : Space d) :
    Tendsto (fun y : ℝ => charPair (rescaled y) (FT (A y)) (FT (g y)) z -
      charPair (-M.Gamma W G) (B y) (M.R y W) z) atTop (𝓝 0) := by
  have ht := ((h.shifted hg hw z).const_mul C).add (hB.mul_const ‖W‖)
  rw [mul_zero,zero_mul,zero_add] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  rw [charPair_shift,charPair_eq (M.gamma_measurable W G).neg]
  have h1 := (osc_bound (M.gamma_measurable W G).neg z).bound (M.R y W)
  rw [one_mul,M.R_norm] at h1
  exact (pair_delta _ _ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_right (hA y hy) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))

end Model
end FLRW
