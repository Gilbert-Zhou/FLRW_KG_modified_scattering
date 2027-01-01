import FLRW.Paralinear.Increment

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace Model
variable (M : Model d) {S t : ℝ}

theorem inc_high (hs : M.CompOrder S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t L : ℝ, 0 ≤ L →
    Dyadic.HighBound d (M.incPhase t) S L (K * |t| * (1+|t| * L^M.k)^3*L^M.k) := by
  obtain ⟨B,hb,hB⟩ := M.mean_tame hs
  obtain ⟨C,hc,hC⟩ := M.rotation_tame hs
  refine ⟨B*C,by positivity,?_⟩
  intro t L hL u hu hf
  obtain ⟨hv,hv'⟩ := bounded_of_ae hf hL
  let Z := B*L^M.k*(C*(1+|t| * L^M.k)^3*hNorm S 0 u)
  have h (x : ℝ) (hx : |x| ≤ |t|) : HBound S 0 (M.meanField (M.R x u)) Z := by
    have hr := hC x u L hv hv' hu
    have hp := (M.R_bounded x u).mpr hv
    have ha := hp.in_ball ((M.R_supNorm x u).le.trans hv')
    apply (hB _ hL _ hr.1 ha).mono
    have hz := hNorm_nonneg S 0 u
    refine mul_le_mul_of_nonneg_left (hr.2.trans ?_) (by positivity)
    gcongr
  have he := hBound_of_deriv (coerciveWeight_of_nonneg (zero_le_one.trans hs.1.le))
    (M.R_deriv hv) (M.mean_rotate_cont hv) h
  rw [M.R_zero] at he
  exact ⟨_,M.inc_ae t u,he.mono (le_of_eq (by unfold Z; ring))⟩

end Model
end FLRW
