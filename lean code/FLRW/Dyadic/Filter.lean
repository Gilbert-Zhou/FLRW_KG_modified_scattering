import FLRW.Dyadic.TransferLimit
import FLRW.Smoothing.Gaussian
import FLRW.Smoothing.Order

/-! Two heat averages, combined so that the low frequency defect
vanishes to fourth order. Each input remains in a fixed L∞ ball. -/
noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Dyadic
open Smoothing
variable {d : ℕ} {A a : ℝ} {u : CField d}

def m (j : ℕ) (ξ : Space d) := exp (-((freq j)⁻¹^2 * ‖ξ‖^2)/2)
def residual (j : ℕ) (ξ : Space d) := (1-m j ξ)^2
def lowPart (j : ℕ) (u : CField d) :=
  heat (freq j)⁻¹ u + heat (freq j)⁻¹ (u - heat (freq j)⁻¹ u)

lemma m_pos (j : ℕ) (ξ : Space d) : 0 < m j ξ := exp_pos _
lemma m_one (j : ℕ) (ξ : Space d) : m j ξ ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (by norm_num))
lemma residual_one (j : ℕ) (ξ : Space d) : residual j ξ ≤ 1 := by
  unfold residual
  nlinarith [m_pos j ξ,m_one j ξ]

lemma lowPart_ft (j : ℕ) (u : CField d) :
    ∀ᵐ ξ ∂volume, FT (lowPart j u) ξ = (↑(1-residual j ξ) : ℂ) * FT u ξ := by
  let t := (freq j)⁻¹
  let v := heat t u
  unfold lowPart
  rw [map_add]
  filter_upwards [Lp.coeFn_add (FT v) (FT (heat t (u-v))),heat_ft t u,
    heat_ft t (u-v),Lp.coeFn_sub (FT u) (FT v)] with ξ ha hb hc hd
  change FT v ξ = (m j ξ : ℂ)*FT u ξ at hb
  rw [map_sub,hd,Pi.sub_apply,hb] at hc
  change FT (heat t (u-v)) ξ = (m j ξ : ℂ) * _ at hc
  change (FT v + FT (heat t (u-v))) ξ = _
  rw [ha,Pi.add_apply,hb,hc,residual]
  push_cast
  ring

lemma lowPart_residual (j : ℕ) (u : CField d) :
    ∀ᵐ ξ ∂volume, FT (u-lowPart j u) ξ = (residual j ξ : ℂ) * FT u ξ := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (FT u) (FT (lowPart j u)),lowPart_ft j u] with ξ hx he
  rw [hx,Pi.sub_apply,he]
  push_cast
  ring

lemma lowPart_ball (hu : u ∈ ball d A) (j : ℕ) : lowPart j u ∈ ball d (3*A) := by
  let t := (freq j)⁻¹
  let v := heat t u
  have hv : v ∈ ball d A := heat_ball hu _
  have he : u-v ∈ ball d (A+A) := by
    change ∀ᵐ x ∂volume, ‖(u-v) x‖ ≤ A+A
    filter_upwards [hu,hv,Lp.coeFn_sub u v] with x hx hy hh
    rw [hh,Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add hx hy)
  change ∀ᵐ x ∂volume, ‖(v + heat t (u-v)) x‖ ≤ 3*A
  filter_upwards [hv,heat_ball he t,Lp.coeFn_add v (heat t (u-v))] with x hx hy hh
  rw [hh,Pi.add_apply]
  exact (norm_add_le _ _).trans (by linarith)

end FLRW.Dyadic
