import FLRW.PairField
import FLRW.FourierReality

/-! Conjugate reflection, arbitrary even weights, and the amplitude energy formula. -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace FLRW
variable {d : ℕ} {s r : ℝ} {w : CField d}

def CPlane.starPair (z : CPlane) : CPlane := (conj z.1,conj z.2)
def PairHermitian (f : Space d → CPlane) : Prop :=
  ∀ᵐ ξ ∂volume, CPlane.starPair (f (-ξ)) = f ξ

theorem freqPair_hermitian (u : Data d) : PairHermitian (freqPair u) := by
  filter_upwards [hermitian_complexify u.1,hermitian_complexify u.2] with ξ h1 h2
  exact Prod.ext h1 h2

theorem ampPair_id (w : CField d) :
    ∀ᵐ ξ ∂volume, FT w ξ = (ampPair w ξ).1 - I * (ampPair w ξ).2 ∧
      conj (FT w (-ξ)) = (ampPair w ξ).1 + I * (ampPair w ξ).2 := by
  have h := FT_pack_ae (unpack w)
  rw [pack_unpack] at h
  filter_upwards [h,ae_neg h,freqPair_hermitian (unpack w)] with ξ h1 h2 h3
  have h4 : conj (ampPair w (-ξ)).1 = (ampPair w ξ).1 := congrArg Prod.fst h3
  have h5 : conj (ampPair w (-ξ)).2 = (ampPair w ξ).2 := congrArg Prod.snd h3
  refine ⟨h1,?_⟩
  change FT w (-ξ) = (ampPair w (-ξ)).1 - I * (ampPair w (-ξ)).2 at h2
  rw [h2,map_sub,map_mul,conj_I,h4,h5,neg_mul,sub_neg_eq_add]

theorem ampPair_quad (w : CField d) :
    ∀ᵐ ξ ∂volume, 2 * quad (ampPair w ξ) = ‖FT w ξ‖ ^ 2 + ‖FT w (-ξ)‖ ^ 2 := by
  filter_upwards [ampPair_id w] with ξ h
  rw [signed_parallelogram,← h.1,← h.2,norm_conj]

theorem ampPair_even_weight (w : CField d) (a : Space d → ℝ)
    (he : ∀ ξ, a (-ξ) = a ξ) (hi : Integrable (fun ξ => a ξ * ‖FT w ξ‖ ^ 2)) :
    Integrable (fun ξ => a ξ * quad (ampPair w ξ)) ∧
      (∫ ξ, a ξ * quad (ampPair w ξ)) = ∫ ξ, a ξ * ‖FT w ξ‖ ^ 2 := by
  apply even_integral hi
  filter_upwards [ampPair_quad w] with ξ h
  rw [he,mul_left_comm,h,mul_add]

def pairDensity (s r : ℝ) (u : Data d) (ξ : Space d) := weight s r ξ ^ 2 * quad (freqPair u ξ)

theorem pairDensity_eq (s r : ℝ) (u : Data d) (ξ : Space d) :
    pairDensity s r u ξ = hDensity s r (complexify u.1) ξ + hDensity s r (complexify u.2) ξ := by
  simp only [pairDensity,quad,freqPair,hDensity,mul_add]

theorem InH.pair_integrable (hw : InH s r w) : Integrable (pairDensity s r (unpack w)) :=
  (ampPair_even_weight w (fun ξ => weight s r ξ ^ 2) (by simp) hw.integrable_density).1

theorem InH.pair_energy (hw : InH s r w) :
    (∫ ξ, pairDensity s r (unpack w) ξ) = hNorm s r w ^ 2 := by
  rw [hNorm_sq hw]
  exact (ampPair_even_weight w (fun ξ => weight s r ξ ^ 2) (by simp) hw.integrable_density).2

theorem inH_of_pair_integrable (h : Integrable (pairDensity s r (unpack w))) : InH s r w := by
  rw [inH_iff_density]
  refine (h.const_mul 2).mono' ?_ ?_
  · simp_rw [show hDensity s r w = fun ξ => ‖weighted s r w ξ‖ ^ 2 from
      funext (hDensity_eq _ _ _)]
    exact (weighted_measurable _ _ _).norm.pow _
  filter_upwards [ampPair_quad w] with ξ hξ
  rw [Real.norm_eq_abs,abs_of_nonneg (hDensity_nonneg _ _ _ _)]
  change _ ≤ 2 * (weight s r ξ ^ 2 * quad (ampPair w ξ))
  rw [mul_left_comm,hξ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

end FLRW
