import FLRW.Taylor.Unit

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {f g b : Space d → ℂ} {u : CField d} {i : Fin d}
  {S s γ L : ℝ}

def strictOrder (d : ℕ) (S a : ℝ) := (d:ℝ)/2 + (S-(d:ℝ)/2)/(S-a)

def strictCost (d : ℕ) (s S a L : ℝ) :=
  slopeLowerCost d s (2*(S-a)) (2*a) * L^(2*(S-a))

lemma lower_bound (hd : LineData i u f g b) (hu : HBound s 0 u L) (ho : Orders S γ)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) (hq : 2 < 2*(S-a))
    (hs : strictOrder d S a < s) :
    Mass (slopeWeight S (2*a) f g) (strictCost d s S a L) := by
  have ht := Slope.threshold (β := 2*a) (S := S) (d := d) (b := s) hq
    (by ring) (by rw [show 2*(S-a)/2 = S-a by ring]; exact hs)
  have hc := slopeLowerCost_nn hq (by positivity) (by linarith) ht
  have hh := (hd.slope (M := 1) ho.one ho.upper ha ha' hq).2 hs hu.1
  exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (hNorm_nonneg _ _ _) hu.2 (by linarith)) hc)⟩

lemma strict_bounds (hd : LineData i u f g b) (hu : HBound s 0 u L) (ho : Orders S γ)
    (h0 : strictOrder d S 0 < s) (ha : strictOrder d S (S-(1+γ)) < s) :
    Mass (slopeWeight S (2*(S-(1+γ))) f g) (strictCost d s S (S-(1+γ)) L) ∧
      PowerBound (2*S) g (strictCost d s S 0 L) := by
  have h1 := lower_bound hd hu ho (by linarith [ho.lower] : 0 ≤ S-(1+γ))
    ho.gap (by linarith [ho.pos]) ha
  have h2 := lower_bound hd hu ho le_rfl (by norm_num) (by linarith [ho.one]) h0
  have he : slopeWeight S (2*0) f g = fun x => ‖g x‖^(2*S) := by
    funext x
    simp [slopeWeight]
  rw [he] at h2
  exact ⟨h1,h2⟩

end FLRW.Taylor
