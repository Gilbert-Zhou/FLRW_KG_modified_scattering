import FLRW.Linear.Graph
import FLRW.SobolevPath

/-! The free comparison symbols are the mass rotation in signed coordinates. -/
noncomputable section
open Real MeasureTheory
namespace FLRW
open Plane
variable {d : ℕ}

def phasor (θ : ℝ) := Complex.exp ((θ:ℂ) * Complex.I)

theorem phasor_eq (θ : ℝ) :
    phasor θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [phasor,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem phasor_neg (θ : ℝ) : phasor (-θ) = (phasor θ)⁻¹ := by
  simp only [phasor,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

def rotateData (θ : ℝ) (u : Data d) : Data d :=
  (cos θ • u.1 + sin θ • u.2,cos θ • u.2 - sin θ • u.1)

theorem unpack_phasor (θ : ℝ) (w : CField d) :
    unpack (phasor θ • w) = rotateData θ (unpack w) := by
  apply Prod.ext <;> apply Lp.ext
  · filter_upwards [realPart_ae (phasor θ • w),Lp.coeFn_smul (phasor θ) w,
      realPart_ae w,imagPart_ae w,Lp.coeFn_neg (imagPart w),
      Lp.coeFn_smul (cos θ) (realPart w),Lp.coeFn_smul (sin θ) (-imagPart w),
      Lp.coeFn_add (cos θ • realPart w) (sin θ • -imagPart w)]
      with x h0 h1 h2 h3 h4 h5 h6 h7
    simp only [unpack,rotateData,h0,h1,h7,Pi.add_apply,h5,h6,Pi.smul_apply,h4,
      Pi.neg_apply,h2,h3,smul_eq_mul]
    simp [phasor_eq,sub_eq_add_neg,-Complex.ofReal_cos,-Complex.ofReal_sin]
  · filter_upwards [imagPart_ae (phasor θ • w),Lp.coeFn_smul (phasor θ) w,
      realPart_ae w,imagPart_ae w,Lp.coeFn_neg (imagPart w),
      Lp.coeFn_smul (cos θ) (-imagPart w),Lp.coeFn_smul (sin θ) (realPart w),
      Lp.coeFn_sub (cos θ • -imagPart w) (sin θ • realPart w),
      Lp.coeFn_neg (imagPart (phasor θ • w))]
      with x h0 h1 h2 h3 h4 h5 h6 h7 h8
    simp only [unpack,rotateData,h8,Pi.neg_apply,h0,h1,h7,Pi.sub_apply,h5,h6,
      Pi.smul_apply,h4,h2,h3,smul_eq_mul]
    simp [phasor_eq,-Complex.ofReal_cos,-Complex.ofReal_sin]
    <;> ring

theorem lift_rot (θ : ℝ) (z : CPlane) :
    CPlane.lift (rot θ) z = (cos θ • z.1 + sin θ • z.2,cos θ • z.2 - sin θ • z.1) := by
  apply CPlane.ext_re_im
  · rw [CPlane.re_lift,rot_apply,CPlane.re_apply,CPlane.re_apply]
    simp [Complex.real_smul,-Complex.ofReal_cos,-Complex.ofReal_sin]
  · rw [CPlane.im_lift,rot_apply,CPlane.im_apply,CPlane.im_apply]
    simp [Complex.real_smul,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem FT_smul_ae (c : ℝ) (u : RField d) :
    ∀ᵐ ξ ∂volume, FT (complexify (c • u)) ξ = c • FT (complexify u) ξ := by
  rw [map_smul,FT_real_smul]
  exact Lp.coeFn_smul _ _

theorem FT_add_ae (u v : RField d) :
    ∀ᵐ ξ ∂volume, FT (complexify (u+v)) ξ = FT (complexify u) ξ + FT (complexify v) ξ := by
  rw [map_add,map_add]
  exact Lp.coeFn_add _ _

theorem FT_sub_ae (u v : RField d) :
    ∀ᵐ ξ ∂volume, FT (complexify (u-v)) ξ = FT (complexify u) ξ - FT (complexify v) ξ := by
  rw [map_sub,map_sub]
  exact Lp.coeFn_sub _ _

theorem freqPair_rotate (θ : ℝ) (u : Data d) :
    ∀ᵐ ξ ∂volume, freqPair (rotateData θ u) ξ = CPlane.lift (rot θ) (freqPair u ξ) := by
  filter_upwards [FT_add_ae (cos θ • u.1) (sin θ • u.2),
    FT_sub_ae (cos θ • u.2) (sin θ • u.1),FT_smul_ae (cos θ) u.1,
    FT_smul_ae (cos θ) u.2,FT_smul_ae (sin θ) u.1,FT_smul_ae (sin θ) u.2]
      with ξ h1 h2 h3 h4 h5 h6
  simp only [rotateData,freqPair,lift_rot,h1,h2,h3,h4,h5,h6]

theorem ampPair_phasor (θ : ℝ) (w : CField d) :
    ∀ᵐ ξ ∂volume, ampPair (phasor θ • w) ξ = CPlane.lift (rot θ) (ampPair w ξ) := by
  simp only [ampPair,unpack_phasor]
  exact freqPair_rotate _ _

namespace Model
variable (M : Model d)

theorem free_pos (t : ℝ) (w : CField d) :
    ∀ᵐ ξ ∂volume, FT (complexify (M.C₀ t w)) ξ =
      (CPlane.lift (rot (M.m*t)) (ampPair w ξ)).1 :=
  (ampPair_phasor (M.m*t) w).mono fun _ h => congrArg Prod.fst h

theorem free_vel (t : ℝ) (w : CField d) :
    ∀ᵐ ξ ∂volume, FT (complexify (M.D₀ t w)) ξ =
      M.m • (CPlane.lift (rot (M.m*t)) (ampPair w ξ)).2 := by
  have he : M.D₀ t w = M.m • (unpack (phasor (M.m*t) • w)).2 := by
    simp [D₀,carrierWave,unpack,phasor]
  rw [he]
  filter_upwards [FT_smul_ae M.m (unpack (phasor (M.m*t) • w)).2,
    ampPair_phasor (M.m*t) w] with ξ h1 h2
  rw [h1,← h2]
  rfl

def G₀ (t : ℝ) (F : RField d) : CField d := M.Z t (0,F)

theorem free_force (t : ℝ) (F : RField d) :
    ∀ᵐ ξ ∂volume, ampPair (M.G₀ t F) ξ = M.m⁻¹ •
      CPlane.lift (rot (-(M.m*t))) (freqPair (0,F) ξ) := by
  have he : M.G₀ t F = phasor (-(M.m*t)) • pack (M.m⁻¹ • ((0,F) : Data d)) := by
    rw [phasor_neg]
    simp only [G₀,Z,carrierWave,phasor,pack,Prod.smul_fst,Prod.smul_snd,smul_zero,map_zero,
      map_smul,zero_sub,← real_smul_field,smul_smul,Complex.ofReal_inv,div_eq_mul_inv]
  rw [he]
  filter_upwards [ampPair_phasor (-(M.m*t)) (pack (M.m⁻¹ • ((0,F) : Data d))),
    freqPair_smul M.m⁻¹ ((0,F) : Data d)] with ξ h1 h2
  rw [h1,ampPair,unpack_pack,h2,Pi.smul_apply,map_smul]

end Model
end FLRW
