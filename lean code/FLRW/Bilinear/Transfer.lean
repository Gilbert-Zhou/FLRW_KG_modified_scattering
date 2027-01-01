import FLRW.Bilinear.Orient

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma diff_eq {F : Space d → ℂ} (h : (u : Space d → ℂ) =ᵐ[volume] F) (i : Fin d) (ρ : ℝ) :
    diffMass ρ i F = ∫⁻ z, ENNReal.ofReal (diffForm ρ i u z) := by
  apply lintegral_congr
  intro z
  have hstep : (stepDiff i u z : Space d → ℂ) =ᵐ[volume] fun x => F (x+z • axis i) - F x := by
    refine (Lp.coeFn_sub (move (z • axis i) u) u).trans ?_
    exact (move_rep _ h.symm).sub h
  have he : (∫⁻ x, ENNReal.ofReal (diffWeight ρ z * ‖stepDiff i u z x‖^2)) =
      ENNReal.ofReal (diffForm ρ i u z) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((lp_sq_integrable _).const_mul _)
      (.of_forall fun _ => mul_nonneg (diffWeight_nonneg _ _) (sq_nonneg _)),
      integral_const_mul,← lp_two_sq]
    rfl
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [hstep] with x hx
  simp only [squareStep,hx]

lemma diff_dir {F : Space d → ℂ} (h : (u : Space d → ℂ) =ᵐ[volume] F)
    (hr : 0 < ρ) (hr' : ρ < 1) (ha : 0 ≤ A) (hl : diffMass ρ i F ≤ ENNReal.ofReal A) :
    Mass (dirDensity ρ i u) (A/diffConst ρ) := by
  have hm : Continuous (stepDiff i u) :=
    ((move_continuous u).comp (continuous_id.smul continuous_const)).sub continuous_const
  have hn : Measurable (diffForm ρ i u) := (diffWeight_meas _).mul (hm.norm.measurable.pow_const 2)
  rw [diff_eq h] at hl
  have ht := Mass.of_extended hn (diffForm_nonneg _ _ _) ha hl
  refine ⟨(diff_integrable_iff hr hr' i u).mp ht.1,(le_div_iff₀ (diffConst_pos hr hr')).mpr ?_⟩
  rw [mul_comm,← diff_integral hr hr' ht.1]
  exact ht.2

def fracCost (ρ K : ℝ) := 4*(16*K)^2*splitCost ρ 1 0 / diffConst ρ

lemma Bounds.dir_mass (h : Bounds T e K) (hr : Range S ρ e) (hp : 0 < ρ) (hd : LineData i u f g b)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hx : ∀ᵐ x ∂volume, RegularPoint i f g b x)
    (hI : Mass (slopeWeight S (index S e) f g) I) (hD : Mass (fun x => (maxAlong i b x)^S) L)
    {U : CField d} (hU : (U : Space d → ℂ) =ᵐ[volume] term T f g) :
    Mass (dirDensity ρ i U) (fracCost ρ K * combined S ρ I L) := by
  have ht := (hr.budget_bound hp hd hf hI hD).mul (16*K)
  have ha : ∀ z : ℝ, ∀ᵐ x ∂volume,
      ‖term T f g (x+z • axis i) - term T f g x‖ ≤
      16*K*majorant e i f g b x z + 16*K*majorant e i f g b (x+z • axis i) (-z) := by
    intro z
    filter_upwards [hx,(measurePreserving_add_right volume (z • axis i)).quasiMeasurePreserving.ae hx]
      with x ha hb
    rw [← mul_add]
    exact h.point hd hf ha hb
  have hc := diff_dir hU hp (by linarith [hr.small]) (mul_nonneg (by norm_num) ht.nn) (orient ht ha)
  refine ⟨hc.1,hc.2.trans_eq ?_⟩
  unfold fracCost
  ring

end FLRW.Bilinear
