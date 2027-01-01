import FLRW.Window.FMTime

noncomputable section
open Real Filter Topology Set MeasureTheory
open scoped ComplexConjugate
namespace FLRW
variable {d : ℕ} {C D H : ℝ} {f g : Space d → ℂ} {u v : CField d}

variable {q : Space d → ℝ}

/-- View a complex-linear multiplier as a bounded real-linear operator. -/
def asReal (d : ℕ) : COp d →L[ℝ] ROp d :=
  ContinuousLinearMap.restrictScalarsL ℂ (CField d) (CField d) ℝ ℝ

lemma asReal_apply (T : COp d) (u : CField d) : asReal d T u = T u := rfl

@[simp] lemma asReal_norm (T : COp d) : ‖asReal d T‖ = ‖T‖ :=
  ContinuousLinearMap.norm_restrictScalars _

lemma fm_unit (hf : MultBound f 1) (hh : ∀ ξ, ‖f ξ‖ = 1) (u : CField d) :
    ‖fm f u‖ = ‖u‖ := by
  apply le_antisymm ((hf.fm_bound u).trans_eq (one_mul _))
  rw [← FT.norm_map (fm _ _),← FT.norm_map u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf.fm_ae u] with ξ hx
  rw [hx,norm_mul,hh,one_mul]

lemma fm_real_inner (hf : MultBound (fun ξ => (q ξ:ℂ)) C) (u v : CField d) :
    inner ℝ (fm (fun ξ => (q ξ:ℂ)) u) v =
      inner ℝ u (fm (fun ξ => (q ξ:ℂ)) v) := by
  have he (w z : CField d) : inner ℝ (FT w) (FT z) = inner ℝ w z := by
    have h := norm_add_sq_real (FT w) (FT z)
    rw [← map_add, FT.norm_map, FT.norm_map, FT.norm_map] at h
    linarith [norm_add_sq_real w z]
  rw [← he,← he u (fm _ _),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.fm_ae u,hf.fm_ae v] with ξ hu hv
  rw [hu,hv,← Complex.real_smul,← Complex.real_smul,real_inner_smul_left,real_inner_smul_right]

lemma fm_contraction (hf : MultBound (fun ξ => (q ξ:ℂ)) C)
    (hc : 0 < C) (hp : D ≤ C) (hl : ∀ ξ, D ≤ q ξ) (hu : ∀ ξ, q ξ ≤ C) :
    ‖(1 : ROp d) - C⁻¹ • asReal d (fm (fun ξ => (q ξ:ℂ)))‖ ≤ 1-D/C := by
  have h0 := sub_nonneg.mpr ((div_le_one hc).mpr hp)
  apply ContinuousLinearMap.opNorm_le_bound _ h0
  intro v
  change ‖v - C⁻¹ • fm (fun ξ => (q ξ:ℂ)) v‖ ≤ _
  rw [← FT.norm_map (_ - _),← FT.norm_map v,map_sub,FT_real_smul]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf.fm_ae v,Lp.coeFn_sub (FT v)
    (C⁻¹ • FT (fm (fun ξ => (q ξ:ℂ)) v)),
    Lp.coeFn_smul C⁻¹ (FT (fm (fun ξ => (q ξ:ℂ)) v))] with ξ hx h1 h2
  simp only [h1,Pi.sub_apply,h2,Pi.smul_apply,hx,← Complex.real_smul,smul_smul]
  rw [show FT v ξ - (C⁻¹*q ξ) • FT v ξ = (1-C⁻¹*q ξ) • FT v ξ by rw [sub_smul,one_smul],inv_mul_eq_div,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hc).mpr (hu ξ)))]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (div_le_div_of_nonneg_right
    (hl ξ) hc.le) _) (norm_nonneg _)

end FLRW
