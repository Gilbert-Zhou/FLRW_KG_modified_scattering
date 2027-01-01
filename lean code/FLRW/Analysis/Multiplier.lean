import FLRW.Analysis.Dominated

/-! Uniformly bounded multiplication on L² and joint convergence in the
strong operator topology along a countably generated filter. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {C : ℝ} {f : Space d → ℂ}

def MultBound (f : Space d → ℂ) (C : ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ ∀ᵐ x ∂volume, ‖f x‖ ≤ C

namespace MultBound

theorem mem (h : MultBound f C) (v : CField d) :
    MemLp (fun x => f x * v x) 2 volume := by
  apply ((Lp.memLp v).const_smul C).of_le (h.1.mul (Lp.aestronglyMeasurable v))
  filter_upwards [h.2] with x hx
  rw [Pi.smul_apply,norm_smul,Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (norm_nonneg _)

def act (h : MultBound f C) (v : CField d) : CField d :=
  (h.mem v).toLp _

theorem ae (h : MultBound f C) (v : CField d) :
    (h.act v : Space d → ℂ) =ᵐ[volume] fun x => f x * v x :=
  (h.mem v).coeFn_toLp

theorem lipschitz (h : MultBound f C) (v u : CField d) :
    ‖h.act v - h.act u‖ ≤ C * ‖v-u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.ae v,h.ae u,h.2,Lp.coeFn_sub (h.act v) (h.act u),Lp.coeFn_sub v u]
    with x hv hu hx h₁ h₂
  simp only [h₁,h₂,Pi.sub_apply,hv,hu,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem tendsto {X : Type*} {l : Filter X} [l.IsCountablyGenerated]
    {g : X → Space d → ℂ} {u : X → CField d} {v : CField d}
    (h : MultBound f C) (hg : ∀ a, MultBound (g a) C)
    (hf : ∀ᵐ x ∂volume, Tendsto (fun a => g a x) l (𝓝 (f x)))
    (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun a => (hg a).act (u a)) l (𝓝 (h.act v)) := by
  have ht : Tendsto (fun a => (hg a).act v) l (𝓝 (h.act v)) := by
    refine tendsto_dom (.of_forall fun a => ((hg a).ae v).symm)
      ((Lp.memLp v).norm.const_smul C) ?_ ?_
    · filter_upwards with a
      filter_upwards [(hg a).2] with x hx
      rw [Pi.smul_apply,smul_eq_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    filter_upwards [h.ae v,hf] with x hx h'
    rw [hx]
    exact h'.mul_const _
  have he : Tendsto (fun a => (hg a).act (u a) - (hg a).act v) l (𝓝 0) := by
    have hh := (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul C
    rw [mul_zero] at hh
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun a => (hg a).lipschitz _ _) hh)
  simpa only [sub_add_cancel,zero_add] using he.add ht

end MultBound
end FLRW
