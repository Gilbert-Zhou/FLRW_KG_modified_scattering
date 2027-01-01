import FLRW.Taylor.Smooth

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {f : Space d → ℂ} {u : CField d}
  {S K Y γ : ℝ} {F : ℂ → ℂ} {D : ℂ → Der}

def unitCost (d : ℕ) (S γ K : ℝ) :=
  factor d S K (bound S γ K 1 1 (tameSlope S γ) (gnOne S))

lemma unitCost_nn (d : ℕ) (S γ K : ℝ) : 0 ≤ unitCost d S γ K := sqrt_nonneg _

theorem Jet.unit_bound (h : Jet γ K Y F D) (ho : Orders S γ)
    (hd : SmoothData u f) (hu : InH S 0 u) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ v : CField d, Rep v (F ∘ f) ∧
      HBound S 0 v (unitCost d S γ K * (Y^S * hNorm S 0 u)) := by
  have hg := gnOne_pos ho.one ho.upper
  have hc := bound_nn (K := K) ho ho.slope_pos.le hg.le
  have hs := zero_lt_one.trans ho.one
  have hz := (norm_le_hNorm hu hs.le).trans (le_mul_of_one_le_left (hNorm_nonneg _ _ _)
    (one_le_rpow h.scale hs.le))
  apply h.lift ho hd.rep hf hc hz
  intro i
  obtain ⟨g,b,hb⟩ := hd.lines i
  obtain ⟨ha,h1⟩ := unit_bounds hb hu hf ho
  refine (h.direction hb hu hf ho ha h1).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_pow,← rpow_mul_natCast h.scale_pos.le,Nat.cast_ofNat,mul_comm S]
  exact tame_compare ho h.scale ho.slope_pos.le hg.le

end FLRW.Taylor
