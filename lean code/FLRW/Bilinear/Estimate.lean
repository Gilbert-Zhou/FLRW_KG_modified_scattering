import FLRW.Bilinear.Bounds

/-! Section 2, eq:second and its reduction to the H^S bound. -/
noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

/-- The right side of eq:second, with explicit constants, at the three actual integrals. -/
theorem Bounds.exact_integrals (h : Bounds T e K) (hr : Range S ρ e)
    (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1) (hu : InH S 0 u) :
    Integrable (slopeWeight S (index S e) f g) ∧
    Integrable (fun x => (maxAlong i b x)^S) ∧ Integrable (amplitude e f g) ∧
    ∃ U : CField d, (U : Space d → ℂ) =ᵐ[volume] term T f g ∧
      Mass (directional ρ i U) (secondCost S ρ K (∫ x, slopeWeight S (index S e) f g x)
        (∫ x, (maxAlong i b x)^S) (∫ x, amplitude e f g x)) := by
  obtain ⟨hx,hI,hD,hA⟩ := hr.bounds hd hf hu
  exact ⟨hI.1,hD.1,hA.1,h.second hr hd hf hx ⟨hI.1,le_rfl⟩ ⟨hD.1,le_rfl⟩ ⟨hA.1,le_rfl⟩⟩

lemma homog (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : p ∈ Icc (0:ℝ) 1) (hl : 0 ≤ L) :
    (A*L)^(1-p)*(B*L)^p = A^(1-p)*B^p*L := by
  rw [mul_rpow ha hl,mul_rpow hb hl,mul_mul_mul_comm,
    ← rpow_add_of_nonneg hl (sub_nonneg.mpr hp.2) hp.1,sub_add_cancel,rpow_one]

def tameCost (S ρ e K : ℝ) :=
  secondCost S ρ K (slopeFactor S e) (maxFactor S) ((slopeFactor S e)^(1-zeroFrac S))

lemma Range.scale (h : Range S ρ e) (hl : 0 ≤ L) (K : ℝ) :
    secondCost S ρ K (slopeFactor S e*L) (maxFactor S*L)
      ((slopeFactor S e*L)^(1-zeroFrac S)*L^(zeroFrac S)) = tameCost S ρ e K * L := by
  have hp : 1 < S := by linarith [h.high]
  have hi : 0 ≤ slopeFactor S e :=
    (slopeCost_pos hp h.upper h.singular.1 h.singular.2 h.greater).le
  have hd : 0 ≤ maxFactor S := mul_nonneg (maxCost_pos hp).le (gnTwo_pos h.high h.upper).le
  have he := homog hi zero_le_one h.zero_order hl
  rw [one_mul,one_rpow,mul_one] at he
  unfold tameCost secondCost combined
  rw [he,homog hi hd h.mix_order hl]
  split <;> ring

/-- Normalized tame estimate including the integer order S = 2. The constant
depends only on the orders and the size and derivative bounds of the coefficient. -/
theorem Bounds.tame (h : Bounds T e K) (hr : Range S ρ e)
    (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1) (hu : InH S 0 u) :
    ∃ U : CField d, (U : Space d → ℂ) =ᵐ[volume] term T f g ∧
      Mass (directional ρ i U) (tameCost S ρ e K * hNorm S 0 u^2) := by
  obtain ⟨hx,hI,hD,hA⟩ := hr.bounds hd hf hu
  rw [← hr.scale (sq_nonneg _)]
  exact h.second hr hd hf hx hI hD hA

end FLRW.Bilinear
