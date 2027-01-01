import FLRW.Middle.Change

noncomputable section
open Real Filter Topology Set MeasureTheory
open scoped ComplexConjugate
namespace FLRW
variable {d : ℕ} {C D H : ℝ} {f g : Space d → ℂ} {u v : CField d}

open Plane
open Complex (I)
variable {j : ℕ} {T : ROp d} {θ : Space d → ℝ}

lemma Plane.rot_plus (a b : ℝ) (x : Plane) : rot a (rot b x) = rot (a+b) x := by
  simp only [rot_apply,cos_add,sin_add]
  apply Prod.ext <;> dsimp <;> ring

lemma lift_plus (a b : ℝ) (z : CPlane) :
    CPlane.lift (rot a) (CPlane.lift (rot b) z) = CPlane.lift (rot (a+b)) z := by
  apply CPlane.ext_re_im <;> simp only [CPlane.re_lift,CPlane.im_lift,rot_plus]

lemma CPlane.encode (t : ℝ) (z : CPlane) :
    let v := CPlane.lift (rot t) z
    v.1 - I*v.2 = phasor t * (z.1 - I*z.2) ∧
    v.1 + I*v.2 = conj (phasor t) * (z.1 + I*z.2) := by
  dsimp only
  rw [lift_rot,phasor_eq]
  constructor <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring

lemma CPlane.encoded_eq {z w : CPlane}
    (ha : z.1 - I*z.2 = w.1 - I*w.2) (hb : z.1 + I*z.2 = w.1 + I*w.2) : z = w := by
  apply Prod.ext
  · linear_combination ha / 2 + hb / 2
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination hb / 2 - ha / 2

structure PairRot (T : ROp d) (θ : Space d → ℝ) : Prop where
  iso : ∀ u, ‖T u‖ = ‖u‖
  pair : ∀ u, ∀ᵐ ξ ∂volume, ampPair (T u) ξ = CPlane.lift (rot (θ ξ)) (ampPair u ξ)

lemma pairRot_id (d : ℕ) : PairRot (1 : ROp d) (fun _ => 0) := by
  refine ⟨fun _ => rfl,?_⟩
  intro u
  filter_upwards with ξ
  change ampPair u ξ = _
  simp [lift_rot]

lemma Model.pairRot_slide (M : Model d) (j : ℕ) (t : ℝ) :
    PairRot (M.slide j t) (M.slideAngle j t) := by
  refine ⟨M.slide_isometry j t,?_⟩
  intro u
  have he : (FT (M.slide j t u) : Space d → ℂ) =ᵐ[volume]
      fun ξ => phasor (M.slideAngle j t ξ) * FT u ξ := (M.slideSymbol_bound j t).fm_ae u
  filter_upwards [ampPair_id (M.slide j t u),ampPair_id u,he,ae_neg he]
    with ξ h1 h2 h3 h4
  have hr := CPlane.encode (M.slideAngle j t ξ) (ampPair u ξ)
  apply CPlane.encoded_eq
  · rw [← h1.1,h3,h2.1,hr.1]
  rw [← h1.2,h4,map_mul,M.slideAngle_even,h2.2,hr.2]

end FLRW
