import FLRW.Bilinear.Scalar
import FLRW.Bilinear.Pointwise

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

def charge (e ρ A B D : ℝ) := size e A B ^ 2 * speed A B D ^ (2*ρ)
def combined (S ρ I L : ℝ) := I + I^(1-mixFrac S ρ)*L^mixFrac S ρ

lemma Range.mix (h : Range S ρ e) (ha : 0 ≤ A) (h₁ : A ≤ 1) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (hz : A = 0 → B = 0) :
    charge e ρ A B D ≤ combined S ρ (A^(-index S e)*B^(2*S)) (D^S) := by
  unfold charge combined speed
  rcases hb.eq_or_lt with he|hb
  · rw [← he]
    simp only [size,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul]
    positivity
  have ha' := lt_of_le_of_ne ha (fun ha => hb.ne' (hz ha.symm))
  rcases le_total (D/B) (B/A) with h₀|h₀
  · rw [max_eq_left h₀,h.first_cost ha' hb]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_right h₀]
  exact (h.second_cost ha' h₁ hb hd).trans (le_add_of_nonneg_left (by positivity))

def amplitude (e : ℝ) (f g : Space d → ℂ) (x : Space d) := size e ‖f x‖ ‖g x‖ ^ 2
def density (e ρ : ℝ) (i : Fin d) (f g b : Space d → ℂ) (x : Space d) :=
  charge e ρ ‖f x‖ ‖g x‖ (maxAlong i b x)

lemma density_nn (e ρ : ℝ) (i : Fin d) (f g b : Space d → ℂ) (x : Space d) :
    0 ≤ density e ρ i f g b x :=
  mul_nonneg (sq_nonneg _) (rpow_nonneg (speed_nn (norm_nonneg _) (norm_nonneg _) _) _)

lemma Range.amplitude_mass (h : Range S ρ e) (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hI : Mass (slopeWeight S (index S e) f g) I) (hB : Mass (fun x => ‖g x‖^2) L) :
    Mass (amplitude e f g) (I^(1-zeroFrac S)*L^zeroFrac S) := by
  have hm := hd.rep.1.measurable
  have hn := hd.cg.measurable
  have hw := weighted_mass (slopeWeight_meas _ _ hm hn) (hn.norm.pow_const 2)
    (slopeWeight_nn _ _ _ _) (fun x => sq_nonneg _) hI hB h.zero_order
  refine mass_of_le (by unfold amplitude size; fun_prop) (fun x => sq_nonneg _) hw ?_
  filter_upwards [hd.nodal] with x hx
  exact h.zero_bound (norm_nonneg _) (hf _) (norm_nonneg _)
    (fun h₀ => norm_eq_zero.mpr (hx (norm_eq_zero.mp h₀)))

lemma Range.density_mass (h : Range S ρ e) (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hI : Mass (slopeWeight S (index S e) f g) I) (hD : Mass (fun x => (maxAlong i b x)^S) L) :
    Mass (density e ρ i f g b) (combined S ρ I L) := by
  have hm := hd.rep.1.measurable
  have hn := hd.cg.measurable
  have hp := maxAlong_meas i hd.cb.measurable
  have hw := weighted_mass (slopeWeight_meas _ _ hm hn) (hp.pow_const S)
    (slopeWeight_nn _ _ _ _) (fun x => rpow_nonneg ENNReal.toReal_nonneg _) hI hD h.mix_order
  have ht : Mass (fun x => combined S ρ (slopeWeight S (index S e) f g x) ((maxAlong i b x)^S))
      (combined S ρ I L) := by
    refine ⟨hI.1.add hw.1,?_⟩
    unfold combined
    rw [integral_add hI.1 hw.1]
    exact add_le_add hI.2 hw.2
  refine mass_of_le (by unfold density charge size speed; fun_prop) (density_nn _ _ _ _ _ _) ht ?_
  filter_upwards [hd.nodal] with x hx
  exact h.mix (norm_nonneg _) (hf _) (norm_nonneg _) ENNReal.toReal_nonneg
    (fun h₀ => norm_eq_zero.mpr (hx (norm_eq_zero.mp h₀)))

end FLRW.Bilinear
