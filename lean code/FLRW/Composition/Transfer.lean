import FLRW.Dyadic.Estimates
import FLRW.Composition.Real
import FLRW.Composition.Band

/-! Nonlinear real interpolation on L∞ balls with arbitrary real logarithmic weights. -/
noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW
open Smoothing
variable {d : ℕ} {a A L C : ℝ} {u v w z : CField d} {F : ℂ → ℂ}

def DiscLip (F : ℂ → ℂ) (A L : ℝ) : Prop :=
  ∀ x y : ℂ, ‖x‖ ≤ A → ‖y‖ ≤ A → ‖F x - F y‖ ≤ L * ‖x-y‖

lemma DiscLip.norm (h : DiscLip F A L) (hu : u ∈ ball d A) (hw : w ∈ ball d A)
    (hv : Acts F u v) (hz : Acts F w z) :
    ‖v-z‖ ≤ L * ‖u-w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu,hw,hv,hz,Lp.coeFn_sub v z,Lp.coeFn_sub u w] with x h1 h2 h3 h4 h5 h6
  simp only [h5,h6,Pi.sub_apply,h3,h4]
  exact h _ _ h1 h2

lemma DiscLip.exists_act (h : DiscLip F A L) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (h0 : F 0 = 0) (hc : Continuous F) (hu : u ∈ ball d A) : ∃ v, Acts F u v := by
  have hi : MemLp (fun x => F (u x)) 2 volume := by
    refine ((Lp.memLp u).const_smul L).of_le
      (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [hu] with x hx
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hl]
    simpa only [h0,sub_zero] using h _ 0 hx (by simpa using ha)
  exact ⟨_,hi.coeFn_toLp⟩

namespace Dyadic

def HighBound (d : ℕ) (F : ℂ → ℂ) (a A C : ℝ) : Prop :=
  ∀ u : CField d, InH a 0 u → u ∈ ball d A →
    ∃ v, Acts F u v ∧ HBound a 0 v (C * hNorm a 0 u)

def Damped (a C : ℝ) (u v : CField d) : Prop := ∀ j, ‖damp a j v‖ ≤ C * ‖damp a j u‖

lemma Damped.mono {B : ℝ} (h : Damped a C u v) (he : C ≤ B) : Damped a B u v :=
  fun j => (h j).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

lemma transfer (d : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 4) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (F : ℂ → ℂ) (A L C : ℝ), 0 ≤ A → 0 ≤ L → 0 ≤ C →
    DiscLip F (3*A) L → HighBound d F a (3*A) C → ∀ u v : CField d,
      u ∈ ball d A → Acts F u v → Damped a (L+C*Q) u v := by
  obtain ⟨Q,hq,hQ⟩ := lowPart_high d ha
  refine ⟨Q,hq,?_⟩
  intro F A L C hA hL hC hF hB u v hu hv j
  have hw := hQ j u
  have he := lowPart_ball hu j
  obtain ⟨z,hz,hz'⟩ := hB _ hw.1 he
  have hu' : u ∈ ball d (3*A) := by
    change ∀ᵐ x ∂volume, ‖u x‖ ≤ 3*A
    filter_upwards [hu] with x hx
    exact hx.trans (by linarith)
  have hn := (hF.norm hu' he hv hz).trans
    (mul_le_mul_of_nonneg_left (defect_norm ha' ha j u) hL)
  have hh : ‖damp a j z‖ ≤ C*Q*‖damp a j u‖ := by
    apply (mul_le_mul_iff_right₀ (rpow_pos_of_pos (freq_pos j) a)).mp
    exact (damp_high hz'.1 j).trans ((hz'.2.trans
      (mul_le_mul_of_nonneg_left hw.2 hC)).trans_eq (by ring))
  rw [add_mul]
  exact (damp_split _ _ v z).trans (add_le_add hn hh)

end Dyadic
end FLRW
