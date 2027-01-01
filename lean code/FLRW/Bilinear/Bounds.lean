import FLRW.Bilinear.Bracket

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

def secondCost (S ρ K I L A : ℝ) :=
  if ρ = 0 then K^2*A else K^2*A + fracCost ρ K * combined S ρ I L

/-- Manuscript eq:second. This accepts arbitrary upper bounds, in particular the
three integrals themselves. At the integer endpoint only the amplitude is used. -/
theorem Bounds.second (h : Bounds T e K) (hr : Range S ρ e) (hd : LineData i u f g b)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hx : ∀ᵐ x ∂volume, RegularPoint i f g b x)
    (hI : Mass (slopeWeight S (index S e) f g) I) (hD : Mass (fun x => (maxAlong i b x)^S) L)
    (hA : Mass (amplitude e f g) A) :
    ∃ U : CField d, (U : Space d → ℂ) =ᵐ[volume] term T f g ∧
      Mass (directional ρ i U) (secondCost S ρ K I L A) := by
  obtain ⟨U,hU,h₀⟩ := h.exists_field hd hf hA
  refine ⟨U,hU,?_⟩
  unfold secondCost
  split
  · next hz =>
    rw [hz]
    exact ⟨(directional_zero _ _).1,(directional_zero _ _).2.trans h₀⟩
  · next hz =>
    exact directional_mass ⟨hr.frac,by linarith [hr.small]⟩ h₀
      (h.dir_mass hr (lt_of_le_of_ne hr.frac (Ne.symm hz)) hd hf hx hI hD hU)

lemma first_mass (hd : LineData i u f g b) (hu : InH S 0 u) (hs : 1 ≤ S) :
    Mass (fun x => ‖g x‖^2) (hNorm S 0 u ^ 2) := by
  have ht := hu.weaken (show (0:ℝ)+1 ≤ S by linarith) le_rfl
  have hg := gradient_spec (hu.mono hs le_rfl)
  have hr := hd.first.gradient_rep hd.rep hd.cg hd.mg hg
  have he := hg.derivative_bound (s:=0) ht.1 i
  refine ⟨(memLp_two_iff_integrable_sq_norm hd.mg.aestronglyMeasurable).mp hd.mg,?_⟩
  rw [hr.norm_sq,← hNorm_basic]
  exact pow_le_pow_left₀ (hNorm_nonneg _ _ _) (he.2.trans ht.2) 2

def slopeFactor (S e : ℝ) := slopeCost S (2*(1+e)) (index S e)
def maxFactor (S : ℝ) := maxCost S * gnTwo S

lemma Range.greater (hr : Range S ρ e) : 2 < 2*(1+e) := by linarith [hr.gap,hr.frac]

lemma Range.bounds (hr : Range S ρ e) (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hu : InH S 0 u) :
    (∀ᵐ x ∂volume, RegularPoint i f g b x) ∧
    Mass (slopeWeight S (index S e) f g) (slopeFactor S e * hNorm S 0 u^2) ∧
    Mass (fun x => (maxAlong i b x)^S) (maxFactor S * hNorm S 0 u^2) ∧
    Mass (amplitude e f g) ((slopeFactor S e * hNorm S 0 u^2)^(1-zeroFrac S)*
      (hNorm S 0 u^2)^zeroFrac S) := by
  have hs : 1 < S := by linarith [hr.high]
  have hi := hd.slope_tame hf hs hr.upper hu hr.singular.1 hr.singular.2 hr.greater
    (by unfold index;ring)
  rw [one_rpow,mul_one] at hi
  obtain ⟨hx,hm⟩ := second_max hd hu hf hr.high hr.upper
  rw [maxBound,← mul_assoc] at hm
  exact ⟨hx.and hd.nodal,hi,hm,hr.amplitude_mass hd hf hi (first_mass hd hu hs.le)⟩

end FLRW.Bilinear
