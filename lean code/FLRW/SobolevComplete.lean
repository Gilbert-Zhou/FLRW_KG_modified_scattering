import FLRW.Sobolev

/-! Inversion on H^{s,r} and completeness for every order used in §1. -/
noncomputable section
open MeasureTheory Set Filter Topology

namespace FLRW
variable {d : ℕ} {s r b q C : ℝ} {f g : CField d}

/-- At s=0,r=0 and for all positive orders, the inverse weight is bounded.
The hypothesis is local to the construction; the theorems below discharge it. -/
def CoerciveWeight (d : ℕ) (s r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ξ : Space d, (weight s r ξ)⁻¹ ≤ C

theorem coerciveWeight_of_pos (hs : 0 < s) (r : ℝ) : CoerciveWeight d s r :=
  weight_inverse_bound hs r

theorem coerciveWeight_of_nonneg (hs : 0 ≤ s) : CoerciveWeight d s 0 := by
  rcases hs.eq_or_lt with h|h
  · subst s
    exact ⟨1,zero_lt_one,fun ξ => by simp⟩
  exact coerciveWeight_of_pos h 0

def unweighted (s r : ℝ) (F : CField d) (ξ : Space d) : ℂ :=
  (weight s r ξ)⁻¹ • F ξ

theorem unweighted_mem (hs : CoerciveWeight d s r) (F : CField d) :
    MemLp (unweighted s r F) 2 volume := by
  obtain ⟨C,hC,h⟩ := hs
  apply ((Lp.memLp F).const_smul C).of_le
  · exact ((continuous_weight s r).inv₀ (fun ξ => (weight_pos s r ξ).ne')).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  · filter_upwards with ξ
    rw [unweighted, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hC, abs_of_pos (inv_pos.mpr (weight_pos _ _ _))]
    exact mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)

def synthesise (hs : CoerciveWeight d s r) (F : CField d) : CField d :=
  FT.symm ((unweighted_mem hs F).toLp _)

theorem weighted_synthesise (hs : CoerciveWeight d s r) (F : CField d) :
    weighted s r (synthesise hs F) =ᵐ[volume] F := by
  filter_upwards [(unweighted_mem hs F).coeFn_toLp] with ξ hξ
  simp only [weighted, synthesise, LinearIsometryEquiv.apply_symm_apply, hξ, unweighted]
  exact smul_inv_smul₀ (weight_pos s r ξ).ne' _

theorem synthesise_mem (hs : CoerciveWeight d s r) (F : CField d) :
    InH s r (synthesise hs F) :=
  (memLp_congr_ae (weighted_synthesise hs F)).mpr (Lp.memLp _)

@[simp] theorem coord_synthesise (hs : CoerciveWeight d s r) (F : CField d) :
    coord (synthesise_mem hs F) = F :=
  Lp.ext ((coord_ae _).trans (weighted_synthesise hs F))

@[simp] theorem synthesise_coord (hs : CoerciveWeight d s r) (hf : InH s r f) :
    synthesise hs (coord hf) = f :=
  coord_injective (synthesise_mem hs _) hf (coord_synthesise hs _)

/-- The concrete coordinate identification as a bijection. -/
def sobolevEquiv (hs : CoerciveWeight d s r) : {f : CField d // InH s r f} ≃ CField d where
  toFun f := coord f.2
  invFun F := ⟨synthesise hs F, synthesise_mem hs F⟩
  left_inv f := Subtype.ext (synthesise_coord hs f.2)
  right_inv F := coord_synthesise hs F

theorem hMetric (d : ℕ) (s r : ℝ) : (H d s r).IsMetric := by
  refine ⟨fun f _ g _ => hNorm_nonneg s r (f-g), ?_, ?_, ?_⟩
  · intro f hf g hg
    exact (hNorm_eq_zero (InH.sub hf hg)).trans sub_eq_zero
  · intro f hf g hg
    exact (hNorm_sub_eq_dist hf hg).trans ((dist_comm _ _).trans (hNorm_sub_eq_dist hg hf).symm)
  · intro f hf g hg k hk
    change hNorm s r (f-k) ≤ hNorm s r (f-g) + hNorm s r (g-k)
    rw [hNorm_sub_eq_dist hf hk,hNorm_sub_eq_dist hf hg,hNorm_sub_eq_dist hg hk]
    exact dist_triangle _ _ _

theorem hComplete (hs : CoerciveWeight d s r) : (H d s r).IsCompleteMetric := by
  refine ⟨hMetric _ _ _, ?_⟩
  intro u hu hc
  let v := fun n => coord (show InH s r (u n) from hu n)
  have hv : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    exact (hNorm_sub_eq_dist (hu i) (hu j)) ▸ hN i hi j hj
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨synthesise hs F, synthesise_mem hs F, ?_⟩
  apply (tendsto_iff_dist_tendsto_zero.mp hF).congr'
  filter_upwards with n
  change dist (v n) F = hNorm s r (u n - synthesise hs F)
  rw [hNorm_sub_eq_dist (hu n) (synthesise_mem hs F), coord_synthesise]

theorem hComplete_pos (hs : 0 < s) (r : ℝ) : (H d s r).IsCompleteMetric :=
  hComplete (coerciveWeight_of_pos hs r)

theorem hComplete_nonneg (hs : 0 ≤ s) : (H d s 0).IsCompleteMetric :=
  hComplete (coerciveWeight_of_nonneg hs)

end FLRW
