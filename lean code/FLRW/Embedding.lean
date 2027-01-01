import FLRW.SobolevComplete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Continuous changes of order and L² closedness of high order balls. -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace FLRW
variable {d : ℕ} {s r b q C : ℝ} {f g : CField d}

theorem hBound_of_fourier (hg : InH s r g) (hC : 0 ≤ C)
    (h : ∀ᵐ ξ ∂volume, weight b q ξ * ‖FT f ξ‖ ≤ C * (weight s r ξ * ‖FT g ξ‖)) :
    HBound b q f (C * hNorm s r g) := by
  have he : ∀ᵐ ξ ∂volume, ‖weighted b q f ξ‖ ≤ ‖(C • coord hg) ξ‖ := by
    filter_upwards [h, Lp.coeFn_smul C (coord hg), coord_ae hg] with ξ hξ hc hg'
    rw [hc, Pi.smul_apply, hg', weighted, weighted, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (weight_pos _ _ _), abs_of_pos (weight_pos _ _ _), abs_of_nonneg hC]
    exact hξ
  have hf : InH b q f := (Lp.memLp _).of_le (weighted_measurable _ _ _) he
  refine ⟨hf, ?_⟩
  rw [← norm_coord hf, ← norm_coord hg, ← Real.norm_of_nonneg hC, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he, coord_ae hf] with ξ hξ hx
  rwa [hx]

theorem InH.compare (hf : InH s r f) (hC : 0 ≤ C)
    (h : ∀ ξ : Space d, weight b q ξ ≤ C * weight s r ξ) :
    HBound b q f (C * hNorm s r f) := by
  apply hBound_of_fourier hf hC
  filter_upwards with ξ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)

theorem InH.weaken (hf : InH s r f) (hb : b ≤ s) (hq : q ≤ r) :
    HBound b q f (hNorm s r f) := by
  have h := hf.compare zero_le_one (b := b) (q := q) (fun ξ => by
    rw [one_mul]; exact weight_mono hb hq ξ)
  rwa [one_mul] at h

theorem InH.mono (hf : InH s r f) (hb : b ≤ s) (hq : q ≤ r) : InH b q f :=
  (hf.weaken hb hq).1

theorem InH.lower (hf : InH s r f) (hb : b < s) (q : ℝ) : InH b q f := by
  obtain ⟨_,hC,h⟩ := weight_dominated (d := d) hb q r
  exact (hf.compare hC.le h).1

theorem norm_le_hNorm (hf : InH s 0 f) (hs : 0 ≤ s) : ‖f‖ ≤ hNorm s 0 f := by
  rw [← hNorm_basic f]
  exact (hf.weaken hs le_rfl).2

theorem hEmbeds_of_bound (hC : 0 < C)
    (h : ∀ ξ : Space d, weight b q ξ ≤ C * weight s r ξ) :
    (H d s r).Embeds (H d b q) := by
  refine ⟨Subset.rfl,fun _ hf => (InH.compare hf hC.le h).1, ?_⟩
  intro x hx ε hε
  refine ⟨ε / C, div_pos hε hC,fun y hy hyx => ?_⟩
  have ht := (InH.sub hy hx).compare hC.le h
  exact ht.2.trans_lt ((lt_div_iff₀' hC).mp hyx)

theorem hEmbeds_lower (hb : b < s) (q r : ℝ) : (H d s r).Embeds (H d b q) := by
  obtain ⟨C,hC,h⟩ := weight_dominated (d := d) hb q r
  exact hEmbeds_of_bound hC h

theorem hEmbeds_mono (hb : b ≤ s) (hq : q ≤ r) : (H d s r).Embeds (H d b q) := by
  apply hEmbeds_of_bound zero_lt_one
  intro ξ
  rw [one_mul]
  exact weight_mono hb hq ξ

/-- Fatou on a subsequence of the Fourier transforms. No a.e. convergence
of the whole sequence is required. -/
theorem hBound_of_tendsto {u : ℕ → CField d}
    (hu : Tendsto u atTop (𝓝 f)) (hb : ∀ n, HBound s r (u n) C) : HBound s r f C := by
  have hC : 0 ≤ C := (hNorm_nonneg _ _ _).trans (hb 0).2
  have hF : Tendsto (fun n => FT (u n)) atTop (𝓝 (FT f)) :=
    (FT.continuous.tendsto f).comp hu
  obtain ⟨v,_,hv⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hlim : ∀ᵐ ξ ∂volume, Tendsto (fun n => weighted s r (u (v n)) ξ)
      atTop (𝓝 (weighted s r f ξ)) := by
    filter_upwards [hv] with ξ hξ
    exact tendsto_const_nhds.smul hξ
  have he : eLpNorm (weighted s r f) 2 volume ≤ ENNReal.ofReal C := by
    apply Lp.eLpNorm_le_of_ae_tendsto (f := fun n => weighted s r (u (v n))) _
      (fun n => weighted_measurable s r _) (weighted_measurable s r _) hlim
    filter_upwards with n
    have hm : MemLp (weighted s r (u (v n))) 2 volume := (hb (v n)).1
    exact (ENNReal.le_ofReal_iff_toReal_le hm.ne hC).mpr (hb (v n)).2
  have hfin := he.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hfin,
    (ENNReal.le_ofReal_iff_toReal_le hfin.ne hC).mp he⟩

theorem isClosed_hBall (s r C : ℝ) : IsClosed {f : CField d | HBound s r f C} := by
  apply IsSeqClosed.isClosed
  exact fun _ _ hu h => hBound_of_tendsto h hu

end FLRW
