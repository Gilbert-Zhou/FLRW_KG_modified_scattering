import FLRW.Linear.Free
import FLRW.Linear.LinearErrors
import FLRW.Linear.WeightedSymbol

/-! Real and imaginary components of the mass-oscillator errors. -/
noncomputable section
open MeasureTheory Real
namespace FLRW
open Plane
variable {d : ℕ}

theorem ampPair_sub (a b : CField d) : ampPair (a-b) =ᵐ[volume] ampPair a - ampPair b := by
  have h := (ampPair_add a ((-1:ℝ) • b)).trans
    (Filter.EventuallyEq.rfl.add (ampPair_smul (-1:ℝ) b))
  simpa only [neg_one_smul,sub_eq_add_neg] using h

theorem CPlane.re_fst (z : CPlane) : (CPlane.re z).1 = z.1.re := rfl
theorem CPlane.im_fst (z : CPlane) : (CPlane.im z).1 = z.1.im := rfl
theorem CPlane.re_snd (z : CPlane) : (CPlane.re z).2 = z.2.re := rfl
theorem CPlane.im_snd (z : CPlane) : (CPlane.im z).2 = z.2.im := rfl

namespace Model
variable {M : Model d} {t : ℝ} {w : CField d} {u : Data d}

theorem posError_lift (ht : 0 ≤ t) (ξ : Space d) (b : CPlane) :
    (CPlane.lift (M.posError t ξ) b).1 =
      (CPlane.lift (M.evolve t ξ) b).1 - (CPlane.lift (rot (M.m*t)) b).1 := by
  apply Complex.ext
  · rw [Complex.sub_re,← CPlane.re_fst,← CPlane.re_fst,← CPlane.re_fst]
    simp only [CPlane.re_lift,M.posError_fst ht]
  · rw [Complex.sub_im,← CPlane.im_fst,← CPlane.im_fst,← CPlane.im_fst]
    simp only [CPlane.im_lift,M.posError_fst ht]

theorem velError_lift (ht : 0 ≤ t) (ξ : Space d) (b : CPlane) :
    (CPlane.lift (M.velError t ξ) b).2 =
      (CPlane.lift (M.evolve t ξ) b).2 - M.m • (CPlane.lift (rot (M.m*t)) b).2 := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.smul_re,← CPlane.re_snd,CPlane.re_lift,
      M.velError_snd ht,smul_eq_mul]
  · simp only [Complex.sub_im,Complex.smul_im,← CPlane.im_snd,CPlane.im_lift,
      M.velError_snd ht,smul_eq_mul]

theorem forceError_lift (M : Model d) (t : ℝ) (ξ : Space d) (z : ℂ) :
    CPlane.lift (M.forceError t ξ) (0,z) =
      CPlane.lift (M.identify t ξ) (0,z) - M.m⁻¹ • CPlane.lift (rot (-(M.m*t))) (0,z) := by
  apply CPlane.ext_re_im <;>
    simp only [map_sub,map_smul,CPlane.re_lift,CPlane.im_lift] <;>
    simp only [CPlane.re_apply,CPlane.im_apply,Complex.zero_re,Complex.zero_im,M.forceError_apply]

theorem Spectral.position_error (h : M.Spectral t w u) (ht : 0 ≤ t) :
    ∀ᵐ ξ ∂volume, FT (complexify (u.1 - M.C₀ t w)) ξ =
      (CPlane.lift (M.posError t ξ) (ampPair w ξ)).1 := by
  filter_upwards [h,FT_sub_ae u.1 (M.C₀ t w),M.free_pos t w] with ξ hξ h1 h2
  unfold applySymbol at hξ
  rw [h1,h2,posError_lift ht,← hξ]
  rfl

theorem Spectral.velocity_error (h : M.Spectral t w u) (ht : 0 ≤ t) :
    ∀ᵐ ξ ∂volume, FT (complexify (u.2 - M.D₀ t w)) ξ =
      (CPlane.lift (M.velError t ξ) (ampPair w ξ)).2 := by
  filter_upwards [h,FT_sub_ae u.2 (M.D₀ t w),M.free_vel t w] with ξ hξ h1 h2
  unfold applySymbol at hξ
  rw [h1,h2,velError_lift ht,← hξ]
  rfl

theorem Spectral.force_error {F : RField d} (h : M.Spectral t w (0,F)) (ht : 0 ≤ t) :
    ∀ᵐ ξ ∂volume, ampPair (w - M.G₀ t F) ξ =
      CPlane.lift (M.forceError t ξ) (freqPair (0,F) ξ) := by
  filter_upwards [h.inverse ht,ampPair_sub w (M.G₀ t F),M.free_force t F] with ξ hξ h1 h2
  rw [h1, Pi.sub_apply,hξ,h2,applySymbol]
  simp [freqPair,M.forceError_lift]

end Model
end FLRW
