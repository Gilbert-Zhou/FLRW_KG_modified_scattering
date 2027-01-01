import FLRW.Taylor.Strict

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {f : Space d → ℂ} {u : CField d}
  {S s γ L K Y Z : ℝ} {F : ℂ → ℂ} {D : ℂ → Der}

lemma strictCost_nn {a : ℝ} (hl : 0 ≤ L) (ha : 0 ≤ a) (ha' : a < 1/2)
    (hq : 2 < 2*(S-a)) (hs : strictOrder d S a < s) :
    0 ≤ strictCost d s S a L := by
  have ht := Slope.threshold (β := 2*a) (S := S) (d := d) (b := s) hq (by ring)
    (by rw [show 2*(S-a)/2 = S-a by ring]; exact hs)
  exact mul_nonneg (slopeLowerCost_nn hq (by positivity) (by linarith) ht) (by positivity)

def scaledCost (d : ℕ) (S s γ K L : ℝ) := factor d S K
  (bound S γ K 1 1 (strictCost d s S (S-(1+γ)) L) (strictCost d s S 0 L))

theorem Jet.scaled_bound (h : Jet γ K Y F D) (ho : Orders S γ)
    (hd : SmoothData u f) (hu : InH S 0 u) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hl : HBound s 0 u L) (h0 : strictOrder d S 0 < s) (ha : strictOrder d S (S-(1+γ)) < s)
    (hz : ‖u‖ ≤ Z) (hs : Y^(2*S) ≤ Z^2)
    (h1 : Y^2 * hNorm S 0 u^2 ≤ Z^2) (h2 : Y^S * hNorm S 0 u^2 ≤ Z^2) :
    ∃ v : CField d, Rep v (F ∘ f) ∧ HBound S 0 v (scaledCost d S s γ K L * Z) := by
  have hc := strictCost_nn hl.nonneg (by linarith [ho.lower]) ho.gap (by linarith [ho.pos]) ha
  have hb := strictCost_nn hl.nonneg le_rfl (by norm_num) (by linarith [ho.one]) h0
  apply h.lift ho hd.rep hf (bound_nn ho hc hb) hz
  intro i
  obtain ⟨g,b,hi⟩ := hd.lines i
  obtain ⟨ha',hb'⟩ := strict_bounds hi hl ho h0 ha
  refine (h.direction hi hu hf ho ha' hb').trans (ENNReal.ofReal_le_ofReal
    (bound_compare ho h.scale_pos h1 h2 ?_ ?_))
  · exact (mul_le_mul_of_nonneg_right hs hc).trans_eq (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_right hs hb).trans_eq (mul_comm _ _)

end FLRW.Taylor
