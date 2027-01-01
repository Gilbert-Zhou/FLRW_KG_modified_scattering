import FLRW.Slope.ComplexLine

/-! From one dimensional intervals to directional differences in Euclidean space. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {f g : Space d → ℂ} {q β : ℝ}

def variation (i : Fin d) (g : Space d → ℂ) (q β : ℝ) (x : Space d) (z : ℝ) :=
  ‖g (x+z • axis i)-g x‖^q / |z|^(1+β)

lemma variation_nn (i : Fin d) (g : Space d → ℂ) (q β : ℝ) (x : Space d) (z : ℝ) :
    0 ≤ variation i g q β x z := by unfold variation; positivity

lemma variation_meas (i : Fin d) (hg : Measurable g) (q β : ℝ) :
    Measurable (Function.uncurry (variation i g q β)) := by
  unfold Function.uncurry variation
  fun_prop

def totalVar (i : Fin d) (g : Space d → ℂ) (q β : ℝ) :=
  ∫⁻ x, ∫⁻ z, ENNReal.ofReal (variation i g q β x z)

lemma line_energy (i : Fin (d+1)) {g : Space (d+1) → ℂ} (hg : Continuous g)
    (q β : ℝ) (y : Transverse d) :
    energyℂ (fun t => g (lineAt i y t)) q β =
      ∫⁻ t, ∫⁻ z, ENNReal.ofReal (variation i g q β (lineAt i y t) z) := by
  refine lintegral_congr fun t => ?_
  have hc : Continuous (fun t => g (lineAt i y t)) := hg.comp (lineAt_cont i y)
  have hm : Measurable (fun s => ENNReal.ofReal
      (jumpℂ (fun t => g (lineAt i y t)) q β t s)) := by
    have ht : Measurable (fun s : ℝ => |t-s|^(1+β)) := by fun_prop
    have hh := (measurable_const (a := g (lineAt i y t))).sub hc.measurable
    exact (hh.norm.pow_const q |>.div ht).ennreal_ofReal
  rw [← (measurePreserving_add_left volume t).lintegral_comp hm]
  refine lintegral_congr fun z => ?_
  simp only [jumpℂ,variation,lineAt_shift, norm_sub_rev (g (lineAt i y t)),
    show t-(t+z) = -z by ring, abs_neg]

theorem direction (i : Fin d) (hd : LineDeriv i f g) (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun x => ‖f x‖^2)) (hq : 1 ≤ q) (hβ : 0 < β) (hb : β < 1) :
    (∫⁻ x, ENNReal.ofReal (density q β ‖f x‖ ‖g x‖)) ≤
      ENNReal.ofReal (baseCost q β) * totalVar i g q β := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hm : Measurable (fun x => ENNReal.ofReal (density q β ‖f x‖ ‖g x‖)) := by
      unfold density
      fun_prop
    have hv : Measurable (fun x => ∫⁻ z, ENNReal.ofReal (variation i g q β x z)) :=
      Measurable.lintegral_prod_right (f := fun x z => ENNReal.ofReal (variation i g q β x z))
        (variation_meas i hg.measurable q β).ennreal_ofReal
    have hj := (lineAt_volume i).integrable_comp_of_integrable hi
    rw [Measure.volume_eq_prod] at hj
    rw [lineAt_integral i hm,totalVar,lineAt_integral i hv,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hj.prod_left_ae] with y hy
    have he : lineAt i y = fun t => lineAt i y 0 + t • axis i := by
      funext t
      simpa only [zero_add] using lineAt_shift i y 0 t
    have ht : ∀ t : ℝ, HasDerivAt (fun r => f (lineAt i y r)) (g (lineAt i y t)) t := by
      rw [he]
      exact hd _
    rw [← line_energy i hg]
    exact complex_line ht (hg.comp (lineAt_cont i y)) hy hq hβ hb

end FLRW.Slope
