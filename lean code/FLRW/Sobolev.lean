import FLRW.Weights

/-! The weighted-coordinate realization in §2.1. -/
noncomputable section
open MeasureTheory Set Filter Topology

namespace FLRW
variable {d : ℕ} {s r b q : ℝ} {f g : CField d}

theorem complexify_ae (u : RField d) :
    ∀ᵐ x ∂volume, complexify u x = (u x : ℂ) := Complex.ofRealCLM.coeFn_compLp u

theorem realPart_ae (u : CField d) :
    ∀ᵐ x ∂volume, realPart u x = (u x).re := Complex.reCLM.coeFn_compLp u

theorem imagPart_ae (u : CField d) :
    ∀ᵐ x ∂volume, imagPart u x = (u x).im := Complex.imCLM.coeFn_compLp u

@[simp] theorem norm_complexify (u : RField d) : ‖complexify u‖ = ‖u‖ := by
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
    filter_upwards [complexify_ae u] with x hx <;> simp [hx]

@[simp] theorem realPart_complexify (u : RField d) : realPart (complexify u) = u := by
  apply Lp.ext
  filter_upwards [complexify_ae u, realPart_ae (complexify u)] with x hx hy
  simp [hx, hy]

theorem norm_realPart_le (f : CField d) : ‖realPart f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [realPart_ae f] with x hx
  rw [hx, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem norm_imagPart_le (f : CField d) : ‖imagPart f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [imagPart_ae f] with x hx
  rw [hx, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

theorem weighted_measurable (s r : ℝ) (f : CField d) :
    AEStronglyMeasurable (weighted s r f) volume :=
  (continuous_weight s r).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)

theorem weighted_sub (s r : ℝ) (f g : CField d) :
    weighted s r (f - g) =ᵐ[volume] weighted s r f - weighted s r g := by
  filter_upwards [Lp.coeFn_sub (FT f) (FT g)] with x hx
  simp only [weighted, map_sub, hx, Pi.sub_apply, smul_sub]

theorem weighted_add (s r : ℝ) (f g : CField d) :
    weighted s r (f + g) =ᵐ[volume] weighted s r f + weighted s r g := by
  filter_upwards [Lp.coeFn_add (FT f) (FT g)] with x hx
  simp only [weighted, map_add, hx, Pi.add_apply, smul_add]

theorem weighted_smul (s r : ℝ) (c : ℂ) (f : CField d) :
    weighted s r (c • f) =ᵐ[volume] c • weighted s r f := by
  filter_upwards [Lp.coeFn_smul c (FT f)] with x hx
  simp only [weighted, map_smul, hx, Pi.smul_apply]
  exact smul_comm _ _ _

theorem InH.add (hf : InH s r f) (hg : InH s r g) : InH s r (f+g) :=
  (memLp_congr_ae (weighted_add s r f g)).mpr (MemLp.add hf hg)

theorem InH.sub (hf : InH s r f) (hg : InH s r g) : InH s r (f-g) :=
  (memLp_congr_ae (weighted_sub s r f g)).mpr (MemLp.sub hf hg)

theorem InH.smul (hf : InH s r f) (c : ℂ) : InH s r (c • f) :=
  (memLp_congr_ae (weighted_smul s r c f)).mpr (MemLp.const_smul hf c)

@[simp] theorem inH_zero (s r : ℝ) : InH s r (0 : CField d) := by
  apply (memLp_congr_ae (g := fun _ => (0 : ℂ)) ?_).mpr (MemLp.zero)
  filter_upwards with x
  simp [weighted]

@[simp] theorem inH_basic (f : CField d) : InH 0 0 f := by
  unfold InH weighted
  simpa using Lp.memLp (FT f)

@[simp] theorem hNorm_basic (f : CField d) : hNorm 0 0 f = ‖f‖ := by
  unfold hNorm weighted
  simp only [weight_basic, one_smul]
  exact (Lp.norm_def (FT f)).symm.trans (FT.norm_map f)

theorem hNorm_nonneg (s r : ℝ) (f : CField d) : 0 ≤ hNorm s r f := ENNReal.toReal_nonneg

def coord (hf : InH s r f) : CField d := MemLp.toLp _ hf

theorem coord_ae (hf : InH s r f) : coord hf =ᵐ[volume] weighted s r f := MemLp.coeFn_toLp hf

@[simp] theorem norm_coord (hf : InH s r f) : ‖coord hf‖ = hNorm s r f :=
  Lp.norm_toLp _ hf

theorem coord_injective (hf : InH s r f) (hg : InH s r g)
    (he : coord hf = coord hg) : f = g := by
  apply FT.injective
  apply Lp.ext
  filter_upwards [coord_ae hf, coord_ae hg] with x hx hy
  rw [he,hy] at hx
  exact (smul_right_injective _ (weight_pos s r x).ne' hx).symm

theorem coord_sub (hf : InH s r f) (hg : InH s r g) :
    coord (hf.sub hg) = coord hf - coord hg := by
  apply Lp.ext
  exact (coord_ae (hf.sub hg)).trans <| (weighted_sub s r f g).trans <|
    ((coord_ae hf).sub (coord_ae hg)).symm.trans (Lp.coeFn_sub _ _).symm

theorem coord_add (hf : InH s r f) (hg : InH s r g) :
    coord (hf.add hg) = coord hf + coord hg := by
  apply Lp.ext
  exact (coord_ae (hf.add hg)).trans <| (weighted_add s r f g).trans <|
    ((coord_ae hf).add (coord_ae hg)).symm.trans (Lp.coeFn_add _ _).symm

theorem coord_smul (hf : InH s r f) (c : ℂ) :
    coord (hf.smul c) = c • coord hf := by
  apply Lp.ext
  filter_upwards [coord_ae (hf.smul c), weighted_smul s r c f,
    coord_ae hf, Lp.coeFn_smul c (coord hf)] with x h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₄, Pi.smul_apply, h₃]

@[simp] theorem coord_zero (s r : ℝ) :
    coord (inH_zero (d := d) s r) = 0 := by
  apply Lp.ext
  filter_upwards [coord_ae (inH_zero (d := d) s r)] with x hx
  simp [hx, weighted]

@[simp] theorem hNorm_zero (s r : ℝ) : hNorm s r (0 : CField d) = 0 := by
  rw [← norm_coord (inH_zero s r), coord_zero, norm_zero]

theorem hNorm_sub_eq_dist (hf : InH s r f) (hg : InH s r g) :
    hNorm s r (f-g) = dist (coord hf) (coord hg) := by
  rw [dist_eq_norm, ← coord_sub, norm_coord]

theorem hNorm_add_le (hf : InH s r f) (hg : InH s r g) :
    hNorm s r (f+g) ≤ hNorm s r f + hNorm s r g := by
  rw [← norm_coord (hf.add hg), coord_add, ← norm_coord hf, ← norm_coord hg]
  exact norm_add_le _ _

theorem hNorm_eq_zero (hf : InH s r f) : hNorm s r f = 0 ↔ f = 0 := by
  rw [← norm_coord hf, norm_eq_zero]
  exact ⟨fun h => coord_injective hf (inH_zero s r) (h.trans (coord_zero _ _).symm),
    fun h => by subst f; exact coord_zero _ _⟩

end FLRW
