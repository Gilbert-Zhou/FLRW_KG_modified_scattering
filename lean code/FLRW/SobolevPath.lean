import FLRW.Embedding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Continuous weighted-coordinate inversion. Convert norm continuity and
differentiability on the half-line without choosing pointwise L² values. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FLRW

variable {d : ℕ} {s r : ℝ} {u : Path d}
variable {f g : CField d}

theorem real_smul_field (c : ℝ) (f : CField d) : (c : ℂ) • f = c • f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (c : ℂ) f, Lp.coeFn_smul c f] with x hx hy
  rw [hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul]

theorem InH.real_smul (hf : InH s r f) (c : ℝ) : InH s r (c • f) := by
  simpa only [real_smul_field] using hf.smul (c : ℂ)

theorem coord_real_smul (hf : InH s r f) (c : ℝ) :
    coord (hf.real_smul c) = c • coord hf := by
  simpa only [real_smul_field] using coord_smul hf (c : ℂ)

theorem hNorm_real_smul (hf : InH s r f) (c : ℝ) :
    hNorm s r (c • f) = |c| * hNorm s r f := by
  rw [← norm_coord (hf.real_smul c), coord_real_smul hf, norm_smul, Real.norm_eq_abs, norm_coord]

theorem norm_synthesise_bound (hs : CoerciveWeight d s r) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CField d, ‖synthesise hs F‖ ≤ C * ‖F‖ := by
  obtain ⟨C,hC,h⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ ξ : Space d, (weight s r ξ)⁻¹ ≤ C from hs
  refine ⟨C,hC,fun F => ?_⟩
  have hW : ∀ ξ : Space d, weight 0 0 ξ ≤ C * weight s r ξ := by
    intro ξ
    rw [weight_basic]
    exact (div_le_iff₀ (weight_pos s r ξ)).mp (by rw [one_div]; exact h ξ)
  have hF := ((synthesise_mem hs F).compare hC.le hW).2
  rwa [hNorm_basic, ← norm_coord (synthesise_mem hs F),coord_synthesise] at hF

def synthesis (hs : CoerciveWeight d s r) : CField d →L[ℂ] CField d :=
  let L : CField d →ₗ[ℂ] CField d :=
    { toFun := synthesise hs
      map_add' := fun F G => by
        apply coord_injective (synthesise_mem hs _) ((synthesise_mem hs F).add (synthesise_mem hs G))
        rw [coord_synthesise,coord_add (synthesise_mem hs F) (synthesise_mem hs G),
          coord_synthesise,coord_synthesise]
      map_smul' := fun c F => by
        apply coord_injective (synthesise_mem hs _) ((synthesise_mem hs F).smul c)
        rw [coord_synthesise,coord_smul (synthesise_mem hs F),coord_synthesise] }
  L.mkContinuous (norm_synthesise_bound hs).choose (norm_synthesise_bound hs).choose_spec.2

@[simp] theorem synthesis_apply (hs : CoerciveWeight d s r) (F : CField d) :
    synthesis hs F = synthesise hs F := rfl

theorem synthesis_injective (hs : CoerciveWeight d s r) :
    Function.Injective (synthesis hs) := by
  intro F G he
  have h : synthesise hs F = synthesise hs G := he
  have hi : (⟨synthesise hs F,synthesise_mem hs F⟩ : {u : CField d // InH s r u}) =
      ⟨synthesise hs G,synthesise_mem hs G⟩ := Subtype.ext h
  exact (sobolevEquiv hs).symm.injective hi

theorem onPath_coords {a : Amplitude d} (ha : (H d s r).OnPath a) :
    ∃ A : Amplitude d, Continuous A ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      A t = coord (show InH s r (a t) from ha.1 t ht) := by
  let A : Amplitude d := fun t => coord
    (show InH s r (a (max t 0)) from ha.1 _ (le_max_right t 0))
  refine ⟨A,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    have hlim : Tendsto (fun y : ℝ => max y 0) (𝓝 t) (𝓝[forwardTime] (max t 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.max continuous_const).continuousAt,
        Eventually.of_forall fun y => show 0 ≤ max y 0 from le_max_right y 0⟩
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine ((ha.2 _ (le_max_right t 0)).comp hlim).congr' ?_
    filter_upwards with y
    exact hNorm_sub_eq_dist (ha.1 _ (le_max_right y 0)) (ha.1 _ (le_max_right t 0))
  · intro t ht
    unfold A
    simp only [max_eq_left ht]

theorem data_onPath_fst (hu : (DataSpace d s).OnPath u) :
    (H d (s+1/2) 0).OnPath (fun t => complexify (u t).1) := by
  refine ⟨fun t ht => (show InData s (u t) from hu.1 t ht).1, ?_⟩
  intro t ht
  refine squeeze_zero (fun y => hNorm_nonneg _ _ _) (fun y => ?_) (hu.2 t ht)
  change hNorm _ _ (complexify (u y).1 - complexify (u t).1) ≤ dataNorm s (u y-u t)
  rw [← map_sub]
  exact le_add_of_nonneg_right (hNorm_nonneg _ _ _)

theorem data_onPath_snd (hu : (DataSpace d s).OnPath u) :
    (H d (s-1/2) 0).OnPath (fun t => complexify (u t).2) := by
  refine ⟨fun t ht => (show InData s (u t) from hu.1 t ht).2, ?_⟩
  intro t ht
  refine squeeze_zero (fun y => hNorm_nonneg _ _ _) (fun y => ?_) (hu.2 t ht)
  change hNorm _ _ (complexify (u y).2 - complexify (u t).2) ≤ dataNorm s (u y-u t)
  rw [← map_sub]
  exact le_add_of_nonneg_left (hNorm_nonneg _ _ _)

theorem real_continuousOn {a : ℝ → RField d}
    (ha : (H d s 0).OnPath (fun t => complexify (a t))) (hs : 0 ≤ s) :
    ContinuousOn a forwardTime := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (ha.2 t ht)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [← norm_complexify, map_sub]
  exact norm_le_hNorm (InH.sub (ha.1 y hy) (ha.1 t ht)) hs

end FLRW
