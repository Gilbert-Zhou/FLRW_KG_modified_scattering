import FLRW.Taylor.Compare

/-! An actual representative and the norm reconstructed from the directional bounds. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {f : Space d → ℂ} {u v : CField d}

structure SmoothData (u : CField d) (f : Space d → ℂ) : Prop where
  rep : Rep u f
  lines : ∀ i : Fin d, ∃ g b, LineData i u f g b

namespace Taylor
variable {S K Y γ C Z : ℝ} {F : ℂ → ℂ} {D : ℂ → Der}

lemma Jet.rep (h : Jet γ K Y F D) (hu : Rep u f) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ v : CField d, Rep v (F ∘ f) ∧ ‖v‖ ≤ K * ‖u‖ := by
  have hm := (h.cont.comp hu.1).aestronglyMeasurable (μ := volume)
  have hs : MemLp (F ∘ f) 2 volume := by
    refine (hu.mem_two.const_smul K).of_le hm (.of_forall fun x => ?_)
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos h.pos]
    exact h.size _ (hf x)
  let v := hs.toLp _
  have hv : Rep v (F ∘ f) := ⟨h.cont.comp hu.1,hs.coeFn_toLp.symm⟩
  refine ⟨v,hv,?_⟩
  rw [← Real.norm_of_nonneg h.pos.le,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hv.2,hu.2,Lp.coeFn_smul K u] with x hx he hk
  rw [← hx,hk,Pi.smul_apply,norm_smul,Real.norm_of_nonneg h.pos.le,← he]
  exact h.size _ (hf x)

def factor (d : ℕ) (S K C : ℝ) :=
  √(((d:ℝ)+1)^S * (K^2 + (d:ℝ) * ((moment third S)⁻¹ * C)))

lemma Jet.lift (h : Jet γ K Y F D) (ho : Orders S γ) (hu : Rep u f) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hc : 0 ≤ C) (hz : ‖u‖ ≤ Z)
    (he : ∀ i : Fin d, energy S (triple i (F ∘ f)) ≤ ENNReal.ofReal (C*Z^2)) :
    ∃ v : CField d, Rep v (F ∘ f) ∧ HBound S 0 v (factor d S K C * Z) := by
  obtain ⟨v,hv,hv'⟩ := h.rep hu hf
  have hs := zero_lt_one.trans ho.one
  have ht := ho.upper
  have hp := third_pos hs ht
  have hn := (norm_nonneg _).trans hz
  obtain ⟨ha,hb⟩ := triple_lower hv hs ht (by positivity) he
  refine ⟨v,hv,ha,le_of_sq_le_sq ?_ (by unfold factor; positivity)⟩
  have hw := pow_le_pow_left₀ (norm_nonneg _) (hv'.trans
    (mul_le_mul_of_nonneg_left hz h.pos.le)) 2
  refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) (by positivity)).trans_eq ?_)
  rw [factor,mul_pow,mul_pow,sq_sqrt (by positivity)]
  ring

end Taylor
end FLRW
