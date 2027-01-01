import FLRW.Slope.Lower

/-! Both inequalities of eq:slope in manuscript parameters, for the full order
range used by the main theorems. Each bound includes integrability. -/
noncomputable section
open Real MeasureTheory
namespace FLRW
variable {d : ℕ} {i : Fin d} {g f b : Space d → ℂ} {u : CField d} {S M s a : ℝ}

theorem LineData.slope (h : LineData i u f g b) (hs : 1 < S) (ht : S < 3)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hq : 2 < 2*(S-a)) :
    ((∀ x, ‖f x‖ ≤ M) → InH S 0 u → Mass (slopeWeight S (2*a) f g)
      (slopeCost S (2*(S-a)) (2*a) * M^(2*(S-a)-2) * hNorm S 0 u ^ 2)) ∧
    ((d:ℝ)/2+(S-(d:ℝ)/2)/(S-a) < s → InH s 0 u → Mass (slopeWeight S (2*a) f g)
      (slopeLowerCost d s (2*(S-a)) (2*a) * hNorm s 0 u ^ (2*(S-a)))) := by
  have he : 2*(S-a)+2*a = 2*S := by ring
  refine ⟨fun hM hu => h.slope_tame hM hs ht hu (by positivity) (by linarith) hq he,?_⟩
  intro hl hu
  apply h.slope_lower hu (by positivity) (by linarith) hq he
  apply Slope.threshold hq he
  rwa [show 2*(S-a)/2 = S-a by ring]

end FLRW
