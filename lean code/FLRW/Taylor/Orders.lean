import FLRW.Taylor.HighEnergy
import FLRW.Analysis.HBound

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {S A B K Y γ k : ℝ} {i : Fin d} {f g b : Space d → ℂ}
  {u : CField d} {F : ℂ → ℂ} {D : ℂ → Der}

structure Orders (S γ : ℝ) : Prop where
  lower : 1+γ < S
  upper : S < 3
  gap : S-(1+γ) < 1/2
  pos : 0 < γ
  small : γ < 1

lemma orders_exist (hk : 0 < k) (hs : 1 < S) (ht : S < 5/2) (hp : S < k+3/2) :
    ∃ γ, Orders S γ ∧ γ < k := by
  have hl : max 0 (S-3/2) < min k (min 1 (S-1)) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨hk,by norm_num,by linarith⟩,by linarith,by linarith,by linarith⟩
  obtain ⟨γ,h1,h2⟩ := exists_between hl
  obtain ⟨hy,hz⟩ := max_lt_iff.mp h1
  obtain ⟨he,h4⟩ := lt_min_iff.mp h2
  obtain ⟨ha,hb⟩ := lt_min_iff.mp h4
  exact ⟨γ,⟨by linarith,by linarith,by linarith,hy,ha⟩,he⟩

lemma Orders.one (h : Orders S γ) : 1 < S := by linarith [h.lower,h.pos]
lemma Orders.mixed (h : Orders S γ) : S < 2+γ := by linarith [h.gap]

def extra (S γ Y H B : ℝ) :=
  if S < 2 then Y^2 * remSum S H else highExtra S γ Y H B

def bound (S γ K Y H A B : ℝ) := jetCost S γ K Y H A (extra S γ Y H B)

lemma Jet.direction (h : Jet γ K Y F D) (hd : LineData i u f g b) (hu : InH S 0 u)
    (hf : ∀ x, ‖f x‖ ≤ 1) (ho : Orders S γ)
    (ha : Mass (slopeWeight S (2*(S-(1+γ))) f g) A) (h1 : PowerBound (2*S) g B) :
    energy S (triple i (F ∘ f)) ≤ ENNReal.ofReal (bound S γ K Y (hNorm S 0 u) A B) := by
  unfold bound extra
  split
  · next ht => exact h.low_energy hd hu hf ho.one ht ho.lower ha
  · next ht =>
    exact h.high_energy hd hu hf (not_lt.mp ht) ho.upper ho.lower ho.mixed ha h1

def tameSlope (S γ : ℝ) := slopeCost S (2*(1+γ)) (2*(S-(1+γ)))

lemma Orders.slope_pos (ho : Orders S γ) : 0 < tameSlope S γ :=
  slopeCost_pos ho.one ho.upper (by linarith [ho.lower]) (by linarith [ho.gap])
    (by linarith [ho.pos])

lemma unit_bounds (hd : LineData i u f g b) (hu : InH S 0 u)
    (hf : ∀ x, ‖f x‖ ≤ 1) (ho : Orders S γ) :
    Mass (slopeWeight S (2*(S-(1+γ))) f g) (tameSlope S γ * hNorm S 0 u^2) ∧
      PowerBound (2*S) g (gnOne S * hNorm S 0 u^2) := by
  have ha := hd.slope_tame hf ho.one ho.upper hu
    (by linarith [ho.lower] : 0 ≤ 2*(S-(1+γ))) (by linarith [ho.gap])
    (by linarith [ho.pos] : 2 < 2*(1+γ)) (by ring)
  have hb := hd.gn1 hf ho.one ho.upper hu
  rw [one_rpow,mul_one] at ha hb
  exact ⟨ha,hb⟩

end FLRW.Taylor
