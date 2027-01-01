import FLRW.Analysis.HBound
import FLRW.Analysis.Representation
import FLRW.Analysis.SupNorm

/-! Filter limits in the concrete metric of H, including arbitrary logarithmic orders. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
variable {d : ℕ} {X Y : Type*} {l : Filter X} {m : Filter Y}
  {s r b q : ℝ} {U : X → CField d} {u : CField d}

structure HTendsto (s r : ℝ) (U : X → CField d) (l : Filter X) (u : CField d) : Prop where
  atLimit : InH s r u
  near : ∀ᶠ x in l, InH s r (U x)
  tends : Tendsto (fun x => hNorm s r (U x-u)) l (𝓝 0)

namespace HTendsto

theorem comp {f : Y → X} (h : HTendsto s r U l u) (hf : Tendsto f m l) :
    HTendsto s r (fun y => U (f y)) m u :=
  ⟨h.atLimit,hf.eventually h.near,h.tends.comp hf⟩

theorem lower (h : HTendsto s r U l u) (hb : b < s) (q : ℝ) :
    HTendsto b q U l u := by
  obtain ⟨C,hC,hc⟩ := weight_dominated (d := d) hb q r
  have ht := h.tends.const_mul C
  rw [mul_zero] at ht
  refine ⟨h.atLimit.lower hb _,h.near.mono (fun _ hx => hx.lower hb _),
    squeeze_zero' (.of_forall fun _ => hNorm_nonneg _ _ _) ?_ ht⟩
  filter_upwards [h.near] with x hx
  exact ((hx.sub h.atLimit).compare hC.le hc).2

theorem L2 (h : HTendsto s r U l u) (hs : 0 < s) : Tendsto U l (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [hNorm_basic] using (h.lower hs 0).tends

theorem norm (h : HTendsto s r U l u) :
    Tendsto (fun x => hNorm s r (U x)) l (𝓝 (hNorm s r u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h.tends
  filter_upwards [h.near] with x hx
  rw [Real.norm_eq_abs,← norm_coord hx,← norm_coord h.atLimit,← norm_coord (hx.sub h.atLimit),
    coord_sub]
  exact abs_norm_sub_norm_le _ _

theorem bound (h : HTendsto s r U l u) :
    ∀ᶠ x in l, HBound s r (U x) (1+hNorm s r u) :=
  (h.near.and (h.norm.eventually (gt_mem_nhds (lt_add_of_pos_left _ zero_lt_one)))).mono
    fun _ hx => ⟨hx.1,hx.2.le⟩

theorem bounded (h : HTendsto s r U l u) (hs : (d:ℝ)/2 < s) :
    ∃ A : ℝ, 0 < A ∧ Bounded u ∧ supNorm u ≤ A ∧
      ∀ᶠ x in l, Bounded (U x) ∧ supNorm (U x) ≤ A := by
  obtain ⟨b,hb,hb'⟩ := exists_between hs
  have h' := h.lower hb' 0
  have hp := embeddingConst_nonneg d b
  have hn := hNorm_nonneg b 0 u
  let A := 1 + embeddingConst d b * (1+hNorm b 0 u)
  have aux (v : CField d) (hv : HBound b 0 v (1+hNorm b 0 u)) :
      Bounded v ∧ supNorm v ≤ A := by
    obtain ⟨hi,he⟩ := hv.1.bounded hb
    exact ⟨hi,(he.trans (mul_le_mul_of_nonneg_left hv.2 hp)).trans
      (le_add_of_nonneg_left zero_le_one)⟩
  obtain ⟨hi,he⟩ := aux u ⟨h'.atLimit,le_add_of_nonneg_left zero_le_one⟩
  exact ⟨A,by unfold A; positivity,hi,he,h'.bound.mono fun _ hx => aux _ hx⟩

end HTendsto
end FLRW
