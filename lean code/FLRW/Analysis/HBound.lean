import FLRW.Linear.Limit

/-! Addition, scalar multiplication and free mass projection in a
single weighted Sobolev norm. -/
noncomputable section
open MeasureTheory Real
namespace FLRW
variable {d : ℕ} {s r C D : ℝ} {u v : CField d}

theorem hNorm_smul (hu : InH s r u) (a : ℂ) :
    hNorm s r (a • u) = ‖a‖ * hNorm s r u := by
  rw [← norm_coord (hu.smul a),coord_smul hu,norm_smul,norm_coord]

theorem HBound.nonneg (h : HBound s r u C) : 0 ≤ C := (hNorm_nonneg _ _ _).trans h.2

theorem HBound.mono (h : HBound s r u C) (hc : C ≤ D) : HBound s r u D := ⟨h.1,h.2.trans hc⟩

theorem HBound.add (hu : HBound s r u C) (hv : HBound s r v D) :
    HBound s r (u+v) (C+D) :=
  ⟨hu.1.add hv.1,(hNorm_add_le hu.1 hv.1).trans (add_le_add hu.2 hv.2)⟩

theorem HBound.smul (hu : HBound s r u C) (a : ℂ) : HBound s r (a • u) (‖a‖ * C) :=
  ⟨hu.1.smul a,(hNorm_smul hu.1 a).trans_le (mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _))⟩

theorem HBound.neg (hu : HBound s r u C) : HBound s r (-u) C := by
  simpa only [neg_one_smul,norm_neg,norm_one,one_mul] using hu.smul (-1)

theorem HBound.sub (hu : HBound s r u C) (hv : HBound s r v D) :
    HBound s r (u-v) (C+D) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem InH.bound (hu : InH s r u) : HBound s r u (hNorm s r u) := ⟨hu,le_rfl⟩

theorem HBound.re (hu : HBound s r u C) : HBound s r (complexify (realPart u)) C := by
  refine HBound.mono (hBound_of_pairDensity hu.1 zero_le_one ?_) (by rw [one_mul]; exact hu.2)
  filter_upwards [quad_amp_complexify (realPart u)] with ξ h
  rw [one_pow,one_mul]
  change weight s r ξ ^ 2 * quad (ampPair (complexify (realPart u)) ξ) ≤ _
  rw [h]
  exact mul_le_mul_of_nonneg_left (sq_fst_le_quad (ampPair u ξ)) (sq_nonneg _)

namespace Model
variable (M : Model d) {t : ℝ} {E : Data d}

theorem free_HBound (t : ℝ) (h : HBound s r u C) :
    HBound s r (complexify (M.C₀ t u)) C := by
  simpa only [C₀,M.carrier_norm,one_mul] using (h.smul (M.carrierWave t)).re

theorem Z_HBound (t : ℝ) (hp : HBound s r (complexify E.1) C)
    (hv : HBound s r (complexify E.2) D) :
    HBound s r (M.Z t E) (C + M.m⁻¹ * D) := by
  have h := (hp.sub (hv.smul (Complex.I / M.m))).smul (M.carrierWave t)⁻¹
  rwa [norm_inv,M.carrier_norm,inv_one,one_mul,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos M.mass,one_div] at h

end Model
end FLRW
