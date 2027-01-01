import FLRW.Smoothing.Extend
import FLRW.Radial.MagnitudeJet
import FLRW.Flow.Rotation

/-! Return from the unit disc to the specified essential bound. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
open Smoothing
variable {d : ℕ} {u v : CField d} {F G : ℂ → ℂ} {A B S r C : ℝ}

def stretch (a : ℝ) (u : CField d) : CField d := (a:ℂ) • u

lemma stretch_ae (a : ℝ) (u : CField d) :
    (stretch a u : Space d → ℂ) =ᵐ[volume] fun x => a • u x := by
  filter_upwards [Lp.coeFn_smul (a:ℂ) u] with x hx
  rw [stretch,hx,Pi.smul_apply,Complex.real_smul,smul_eq_mul]

lemma stretch_norm (ha : 0 ≤ A) (u : CField d) :
    ‖stretch A u‖ = A * ‖u‖ := by
  rw [stretch,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha]

lemma HBound.stretch (hu : HBound S r u C) (ha : 0 ≤ A) :
    HBound S r (FLRW.stretch A u) (A*C) := by
  simpa only [FLRW.stretch,Complex.norm_real,Real.norm_of_nonneg ha] using hu.smul (A:ℂ)

lemma hNorm_stretch (hu : InH S r u) (ha : 0 ≤ A) :
    hNorm S r (stretch A u) = A*hNorm S r u := by
  rw [stretch,hNorm_smul hu,Complex.norm_real,Real.norm_of_nonneg ha]

lemma Acts.dilate (h : Acts F u v) (he : ∀ z, G (A • z) = B • F z) :
    Acts G (FLRW.stretch A u) (FLRW.stretch B v) := by
  unfold Acts
  filter_upwards [stretch_ae A u,stretch_ae B v,h] with x ha hb hx
  rw [hb,ha,hx,he]

lemma Acts.unscale (h : Acts F (stretch A⁻¹ u) v) (ha : 0 < A)
    (he : ∀ z, G (A • z) = B • F z) : Acts G u (stretch B v) := by
  have hh : stretch A (stretch A⁻¹ u) = u := by
    simp only [stretch,Complex.ofReal_inv,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
  simpa only [hh] using h.dilate he

lemma ball_unit (hu : u ∈ ball d A) (ha : 0 < A) : stretch A⁻¹ u ∈ ball d 1 := by
  change ∀ᵐ x ∂volume, ‖stretch A⁻¹ u x‖ ≤ 1
  filter_upwards [stretch_ae A⁻¹ u,hu] with x hx he
  rw [hx,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  exact inv_mul_le_iff₀ ha |>.mpr (by rw [mul_one]; exact he)

lemma ball_zero (hu : u ∈ ball d 0) : u = 0 := by
  apply Lp.ext
  filter_upwards [hu] with x hx
  simpa using norm_le_zero_iff.mp hx

lemma Bounded.in_ball (hu : Bounded u) (h : supNorm u ≤ A) : u ∈ ball d A :=
  hu.ae_le.mono fun _ hx => hx.trans h

end FLRW
