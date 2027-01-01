import FLRW.Fractional.Comparison

/-! The pure-direction norms control the isotropic norm and conversely. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {s : ℝ} {u : CField d}

def dirEnergy (s : ℝ) (i : Fin d) (u : CField d) := ∫ ξ, dirDensity s i u ξ

theorem InH.direction (h : InH s 0 u) (hs : 0 ≤ s) (i : Fin d) :
    Integrable (dirDensity s i u) ∧ dirEnergy s i u ≤ hNorm s 0 u ^ 2 := by
  have hi := h.integrable_density
  have hd : Integrable (dirDensity s i u) := by
    apply hi.mono' (dirDensity_meas _ _ _)
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (dirDensity_nonneg _ _ _ _)]
    exact dirDensity_le hs i u ξ
  rw [hNorm_sq h]
  exact ⟨hd,integral_mono hd hi (dirDensity_le hs i u)⟩

theorem inH_of_directions (hs : 0 < s) (h : ∀ i, Integrable (dirDensity s i u)) :
    InH s 0 u ∧ hNorm s 0 u ^ 2 ≤ ((d:ℝ)+1)^s * (‖u‖^2 + ∑ i, dirEnergy s i u) := by
  let F := fun ξ => ((d:ℝ)+1)^s * (‖FT u ξ‖^2 + ∑ i, dirDensity s i u ξ)
  have hi (i : Fin d) (_ : i ∈ Finset.univ) := h i
  have hf : Integrable F := ((lp_sq_integrable _).add (integrable_finsetSum _ hi)).const_mul _
  have hm : AEStronglyMeasurable (hDensity s 0 u) volume :=
    ((continuous_weight s 0).aestronglyMeasurable.pow 2).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  have hu : InH s 0 u := by
    rw [inH_iff_density]
    apply hf.mono' hm
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (hDensity_nonneg _ _ _ _)]
    exact dirDensity_sum hs _ _
  refine ⟨hu,?_⟩
  rw [hNorm_sq hu]
  refine (integral_mono hu.integrable_density hf (dirDensity_sum hs u)).trans_eq ?_
  unfold F dirEnergy
  rw [integral_const_mul,integral_add (lp_sq_integrable _) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi,← lp_two_sq,FT.norm_map]

theorem InH.dirEnergy_sum (h : InH s 0 u) (hs : 0 ≤ s) :
    ‖u‖^2 + ∑ i, dirEnergy s i u ≤ ((d:ℝ)+1) * hNorm s 0 u ^ 2 := by
  rw [add_mul,one_mul,add_comm _ (hNorm _ _ _ ^ 2)]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_le_hNorm h hs) 2) ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h.direction hs i).2)

end FLRW
