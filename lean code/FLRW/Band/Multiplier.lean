import FLRW.Analysis.Multiplier
import FLRW.Linear.Graph

noncomputable section
open Real Filter Topology Set MeasureTheory
open scoped ComplexConjugate
namespace FLRW
variable {d : ℕ} {C D H : ℝ} {f g : Space d → ℂ} {u v : CField d}

abbrev COp (d : ℕ) := CField d →L[ℂ] CField d

namespace MultBound

lemma bound (h : MultBound f C) (v : CField d) : ‖h.act v‖ ≤ C * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.ae v,h.2] with x hx h'
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right h' (norm_nonneg _)

lemma add_act (h : MultBound f C) (u v : CField d) : h.act (u+v) = h.act u + h.act v := by
  apply Lp.ext
  filter_upwards [h.ae (u+v),h.ae u,h.ae v,Lp.coeFn_add u v,Lp.coeFn_add (h.act u) (h.act v)]
    with x h1 h2 h3 h4 h5
  simp only [h1,h4,h5,h2,h3,Pi.add_apply,mul_add]

lemma smul_act (h : MultBound f C) (z : ℂ) (v : CField d) : h.act (z • v) = z • h.act v := by
  apply Lp.ext
  filter_upwards [h.ae (z • v),h.ae v,Lp.coeFn_smul z v,Lp.coeFn_smul z (h.act v)] with x h1 h2 h3 h4
  simp only [h1,h4,h2,h3,Pi.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

def op (h : MultBound f C) : COp d :=
  LinearMap.mkContinuous
    ({toFun := h.act,map_add' := h.add_act,map_smul' := h.smul_act} : CField d →ₗ[ℂ] CField d)
    C h.bound

end MultBound

open Classical in
def mulC (f : Space d → ℂ) : COp d :=
  if h : ∃ C, MultBound f C then h.choose_spec.op else 0

def fm (f : Space d → ℂ) : COp d :=
  FT.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((mulC f).comp FT.toLinearIsometry.toContinuousLinearMap)

namespace MultBound

theorem mulC_ae (h : MultBound f C) (u : CField d) :
    (mulC f u : Space d → ℂ) =ᵐ[volume] fun x => f x * u x := by
  have he : ∃ C, MultBound f C := ⟨C,h⟩
  rw [mulC,dite_eq_left he]
  exact he.choose_spec.ae _

theorem fm_ae (h : MultBound f C) (u : CField d) :
    (FT (fm f u) : Space d → ℂ) =ᵐ[volume] fun ξ => f ξ * FT u ξ := by
  change (FT (FT.symm (mulC f (FT u))) : Space d → ℂ) =ᵐ[volume] _
  rw [FT.apply_symm_apply]
  exact h.mulC_ae _

theorem mulC_bound (h : MultBound f C) (u : CField d) : ‖mulC f u‖ ≤ C * ‖u‖ := by
  rw [show mulC f u = h.act u from Lp.ext ((h.mulC_ae u).trans (h.ae u).symm)]
  exact h.bound _

theorem fm_bound (h : MultBound f C) (u : CField d) : ‖fm f u‖ ≤ C * ‖u‖ := by
  change ‖FT.symm (mulC f (FT u))‖ ≤ _
  rw [FT.symm.norm_map,← FT.norm_map u]
  exact h.mulC_bound _

theorem fm_norm (h : MultBound f C) (hc : 0 ≤ C) : ‖fm f‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hc h.fm_bound

end MultBound
end FLRW
