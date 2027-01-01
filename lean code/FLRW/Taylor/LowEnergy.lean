import FLRW.Taylor.MixedIntegral

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {S A K Y γ : ℝ} {i : Fin d} {f g b : Space d → ℂ}
  {u : CField d} {F : ℂ → ℂ} {D : ℂ → Der}

def remCost (S H j : ℝ) := moment firstError S * |j|^(2*S) * H^2

def remSum (S H : ℝ) := 2*(2*(remCost S H 1 + remCost S H 2) + remCost S H 3)

def jetCost (S γ K Y H A E : ℝ) :=
  (14*K)^2 * (2*(2*(Y^2*(moment third S * H^2) +
    splitCost S 3 (1+γ) * (6*Y)^(2*S) * A) + E))

lemma low_sum (hd : LineData i u f g b) (hu : InH S 0 u) (hs : 1 < S) (ht : S < 2) :
    SquareBound S (fun x z => ‖remainder i f g 1 x z‖ + ‖remainder i f g 2 x z‖ +
      ‖remainder i f g 3 x z‖) (remSum S (hNorm S 0 u)) := by
  have hh (j : ℝ) : SquareBound S (fun x z => ‖remainder i f g j x z‖)
      (remCost S (hNorm S 0 u) j) :=
    SquareBound.norm (remainder_cont i hd.rep.1 hd.cg j) (by
      have := moment_nn firstError S
      unfold remCost
      positivity) (remainder_upper hd hu hs ht j)
  exact ((hh 1).add (hh 2)).add (hh 3)

lemma first_parts (hd : LineData i u f g b) (hu : InH S 0 u)
    (hs : 0 < S) (ht : S < 3) (hb : 1+γ < S) (hy : 0 < Y)
    (h : Mass (slopeWeight S (2*(S-(1+γ))) f g) A) :
    SquareBound S (fun x z => Y*‖triple i f x z‖ + pure γ Y f g x z)
      (2*(Y^2*(moment third S * hNorm S 0 u^2) +
        splitCost S 3 (1+γ) * (6*Y)^(2*S) * A)) := by
  have hh := SquareBound.norm (triple_cont i hd.rep.1)
    (mul_nonneg (moment_nn third S) (sq_nonneg _)) (triple_upper hd.rep i hs ht hu)
  exact (hh.mul Y).add (pure_bound hd hy hs ht hb h)

lemma Jet.low_energy (h : Jet γ K Y F D) (hd : LineData i u f g b) (hu : InH S 0 u)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hs : 1 < S) (ht : S < 2) (hb : 1+γ < S)
    (ha : Mass (slopeWeight S (2*(S-(1+γ))) f g) A) :
    energy S (triple i (F ∘ f)) ≤ ENNReal.ofReal
      (jetCost S γ K Y (hNorm S 0 u) A (Y^2 * remSum S (hNorm S 0 u))) := by
  have hp := first_parts hd hu (zero_lt_one.trans hs) (by linarith) hb h.scale_pos ha
  have hh := (hp.add ((low_sum hd hu hs ht).mul Y)).mul (14*K)
  exact hh.energy_le (.of_forall (h.low_point hf i g))

end FLRW.Taylor
