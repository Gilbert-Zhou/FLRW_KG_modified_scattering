import FLRW.Radial.WaveThird

noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
variable {L A B C k γ : ℝ} {r : ℂ → ℝ} {w h : ℂ}

def waveCost (C : ℝ) := C^3 + 7*C^2 + 4*C

lemma cost_bound {x Y : ℝ} (hc : 0 < C) (hl : 0 ≤ L) (hy : 1 ≤ Y)
    (hL : L ≤ Y) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    wCost L (C*x) (C*x^2) (C*x^3) + 3*x*((L*(C*x))^2 + L*(C*x^2))
      ≤ waveCost C * L * Y^2 * x^3 := by
  have h1 : 6+x ≤ 7 := by linarith
  have h2 : Y ≤ Y^2 := by nlinarith
  have h3 := hL.trans h2
  have h4 := hy.trans h2
  calc
    _ = (L^2*C^3 + (6+x)*L*C^2 + 1*(4*C))*L*x^3 := by unfold wCost; ring
    _ ≤ (Y^2*C^3 + 7*Y^2*C^2 + Y^2*(4*C))*L*x^3 := by gcongr
    _ = _ := by unfold waveCost; ring

def rotate (k L : ℝ) (z : ℂ) := z * wave L (fun x => ‖x‖^k) z

lemma rotate_bound (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L Y : ℝ), 1 ≤ Y → |L| ≤ Y →
      ∀ w h : ℂ, ‖w‖ = 1 → 6*‖h‖ ≤ 1 →
        ‖inc h (inc h (inc h (rotate k L))) w‖ ≤ C * |L| * Y^2 * ‖h‖^3 := by
  obtain ⟨C,hC,hT⟩ := (norm_pow_smooth k).third_bound
  have hc := zero_lt_one.trans_le hC
  refine ⟨waveCost C,by unfold waveCost; positivity,?_⟩
  intro L Y hy hL w h hw hh
  exact (product_bound L (hT w h hw hh) hw).trans (cost_bound hc (abs_nonneg _) hy hL
    (norm_nonneg _) (by linarith))

end FLRW.Radial
