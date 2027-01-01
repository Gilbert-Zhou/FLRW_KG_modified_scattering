import FLRW.Smoothing.Gaussian
import FLRW.Smoothing.Data
import FLRW.Taylor.Scaled

/-! Extension to all bounded Sobolev functions. -/
noncomputable section
open Real MeasureTheory Filter Set Topology Metric
namespace FLRW
variable {d : ℕ} {u v w : CField d} {F : ℂ → ℂ} {f : Space d → ℂ}

def Acts (F : ℂ → ℂ) (u v : CField d) : Prop :=
  (v : Space d → ℂ) =ᵐ[volume] fun x => F (u x)

theorem Acts.unique (hv : Acts F u v) (hw : Acts F u w) : v = w := Lp.ext (hv.trans hw.symm)

theorem Rep.acts (hu : Rep u f) (hv : Rep v (F ∘ f)) : Acts F u v :=
  hv.2.symm.trans (hu.2.mono fun _ he => congrArg F he)

theorem Acts.rep (h : Acts F u v) (hu : Rep u f) (hc : Continuous F) :
    Rep v (F ∘ f) := ⟨hc.comp hu.1,(h.trans (hu.2.symm.mono fun _ he => congrArg F he)).symm⟩

namespace Taylor
open Smoothing
variable {S s γ L K Y C Z : ℝ} {D : ℂ → Der}

lemma Jet.lip (h : Jet γ K Y F D) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖F x-F y‖ ≤ K * Y * ‖x-y‖ := by
  apply (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (h.deriv z).hasFDerivWithinAt) _ (by simpa using hy) (by simpa using hx)
  intro z hz
  have he : ‖z‖ ≤ 1 := by simpa using hz
  exact h.bounded _ (by linarith)

lemma Jet.acts (h : Jet γ K Y F D) (hu : u ∈ Smoothing.ball d 1) :
    ∃ v, Acts F u v := by
  have hm : MemLp (fun x => F (u x)) 2 volume := by
    refine ((Lp.memLp u).const_smul K).of_le
      (h.cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [hu] with x hx
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg h.pos.le]
    exact h.size _ hx
  exact ⟨_,hm.coeFn_toLp⟩

lemma Jet.extend (h : Jet γ K Y F D) (hu : u ∈ Smoothing.ball d 1)
    (hs : ∀ n : ℕ, ∀ x, ‖representative (regular n u) x‖ ≤ 1)
    (hb : ∀ n : ℕ, ∃ v, Rep v (F ∘ representative (regular n u)) ∧ HBound S 0 v C) :
    ∃ v, Acts F u v ∧ HBound S 0 v C := by
  obtain ⟨v,hv⟩ := h.acts hu
  choose w hw hw' using hb
  refine ⟨v,hv,hBound_of_tendsto ?_ hw'⟩
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (regular_tendsto u)).const_mul (K*Y)
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu,hv,(regular_smooth n u).rep.2,(hw n).2,Lp.coeFn_sub (w n) v,
    Lp.coeFn_sub (regular n u) u] with x hx he ha hb hc hd
  simp only [hc,hd,Pi.sub_apply,← hb,Function.comp_apply,he,← ha]
  exact h.lip (hs n x) hx

end Taylor
end FLRW
