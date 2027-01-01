import FLRW.Paralinear.IncrementTame

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace Model
variable {M : Model d} {s e b₁ S ζ η A Z K : ℝ} {j : ℕ}

theorem df_inc (M : Model d) (t : ℝ) (hu : Bounded u) (v : CField d) :
    df (M.incD t) u v = df (M.phaseD t) u v - v := by
  have hc : Continuous (M.incD t) := (M.phaseD_cont t).sub continuous_const
  apply Lp.ext
  filter_upwards [df_ae hc hu v,df_ae (M.phaseD_cont t) hu v,
    Lp.coeFn_sub (df (M.phaseD t) u v) v] with x h1 h2 h3
  rw [h1,h3,Pi.sub_apply,h2]
  rfl

namespace BandParameters
variable (h : M.BandParameters s b₁ b S γ ζ η) (P : SquarePartition d)
include h

lemma comp : M.CompOrder S := by
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := h
  exact ⟨by linarith [M.d_ge],h2⟩

theorem rotation_estimate :
    ∃ B : ℝ, 0 < B ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ (t : ℝ) {Z : ℝ} {u : CField d},
      HBound b 0 u Z →
      ‖P.project j (M.R t u) - df (M.phaseD t) u (P.project j u)‖ ≤
      B * |t| * (1+|t| * (bandScale d b * Z)^M.k)^3 * Z^M.p * freq j^(-(s+4*η)) := by
  obtain ⟨A,ha,hA⟩ := h.decay P
  obtain ⟨K,hk,hK⟩ := M.inc_tame h.comp
  refine ⟨_,mul_pos (M.decayCost_pos b ha) hk,?_⟩
  intro j hj t Z u hu
  have hb := (hu.sup h.2.2.1).1
  have he := (hK t _ (mul_nonneg bandScale_pos.le hu.nonneg)).project hA hj hu (M.inc_ae t u)
  rw [M.df_inc t hb,P.project_sub,sub_sub_sub_cancel_right] at he
  exact he.trans_eq (by ring)

theorem magnitude_estimate :
    ∃ B : ℝ, 0 < B ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {Z : ℝ} {u v : CField d},
      HBound b 0 u Z → Acts M.magnitude u v →
      ‖P.project j v - df M.magnitudeD u (P.project j u)‖ ≤ B * Z^M.p * freq j^(-(s+4*η)) :=
  h.power_estimate P (M.magnitude_band_tame h.comp)

theorem N_estimate :
    ∃ B : ℝ, 0 < B ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {Z : ℝ} {x : RField d},
      HBound b 0 (complexify x) Z →
      ‖P.project j (complexify (M.powerField x)) -
        df M.powerD (complexify x) (P.project j (complexify x))‖ ≤
          B * Z^M.p * freq j^(-(s+4*η)) := by
  obtain ⟨B,hb,hB⟩ := h.power_estimate P (M.polar_band_tame h.comp)
  exact ⟨B,hb,fun {_} hj {_ _} hx => hB hj hx (M.power_acts (hx.real_sup h.2.2.1).1)⟩

end BandParameters
end Model
end FLRW
