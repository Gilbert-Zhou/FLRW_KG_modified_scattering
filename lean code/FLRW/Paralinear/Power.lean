import FLRW.Paralinear.Homogeneous

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

open Radial

namespace Model
variable (M : Model d) {F : ℂ → ℂ} {D : ℂ → Der} {S : ℝ}

def BandTame (S L K : ℝ) (F : ℂ → ℂ) (D : ℂ → Der) : Prop :=
  DiscJet F D M.θ L (K*L^M.k) (K*L^(M.k-M.θ)) ∧ Dyadic.HighBound d F S L (K*L^M.k)

theorem power_band_tame (hD : Continuous D) (he : ∀ z, HasFDerivAt F (D z) z)
    (hn : ∀ z, ‖D z‖ ≤ M.p * ‖z‖^M.k) (hd : Homogeneous M.k D)
    (hh : ∃ C : ℝ, 0 < C ∧ LocalHolder M.θ C D)
    (ht : ∃ C, 0 ≤ C ∧ PowerTame d S M.k C F) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 ≤ L → M.BandTame S L K F D := by
  obtain ⟨C,hc,hC⟩ := hh
  obtain ⟨B,hb,hB⟩ := ht
  let K := M.p + C * 2^(M.k-M.θ) + B
  have hp := M.p_pos
  have hx : 0 < C*2^(M.k-M.θ) := by positivity
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,fun L hL => ⟨⟨M.θ_pos,by positivity,by positivity,hD,he,?_,?_⟩,?_⟩⟩
  · intro z hz
    exact (hn _).trans (mul_le_mul (by unfold K; linarith)
      (rpow_le_rpow (norm_nonneg _) hz M.k_pos.le) (by positivity) hk.le)
  · intro z w hz hw
    exact (hd.disc hC M.θ_pos hc.le hL hz hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)) (by positivity))
  intro u hu hv
  obtain ⟨v,hv',h⟩ := hB _ _ hL hu hv
  exact ⟨v,hv',h.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)) (hNorm_nonneg _ _ _))⟩

theorem polar_band_tame (hs : M.CompOrder S) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 ≤ L → M.BandTame S L K M.polarPower M.powerD :=
  M.power_band_tame M.powerD_cont M.polarPower_deriv M.powerD_norm M.powerD_hom
    (power_holder M M.θ_pos (min_le_right _ _) (min_le_left _ _)) (M.polar_tame hs)

theorem magnitude_band_tame (hs : M.CompOrder S) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 ≤ L → M.BandTame S L K M.magnitude M.magnitudeD := by
  obtain ⟨C,hc,hC⟩ := M.magnitudeD_hom.holder M.magnitudeD_smooth M.θ_pos
    (min_le_right _ _) (min_le_left _ _) M.p_pos.le M.magnitudeD_norm
  exact M.power_band_tame M.magnitudeD_cont M.magnitude_deriv M.magnitudeD_norm M.magnitudeD_hom
    ⟨_,zero_lt_one.trans_le hc,hC⟩ (M.magnitude_tame hs)

end Model
end FLRW
