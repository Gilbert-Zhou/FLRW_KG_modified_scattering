import FLRW.Band.Scale

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}


def earlyDisp (M : Model d) := 4*M.m*M.energyBound
def earlySource (M : Model d) := 4*M.energyBound/M.m

lemma earlyDisp_pos (M : Model d) : 0 < M.earlyDisp :=
  mul_pos (mul_pos (by norm_num) M.mass) M.energyBound_pos

lemma earlySource_pos (M : Model d) : 0 < M.earlySource :=
  div_pos (mul_pos (by norm_num) M.energyBound_pos) M.mass

theorem Spectral.first_position {X : Data d} (h : M.Spectral (time y) u X)
    (hy : 0 ≤ y) (hu : PairBand j u) :
    ‖X.1‖ ≤ √(M.earlyDisp*M.earlyFactor j y) * ‖u‖ := by
  rw [← norm_complexify]
  have ht := time_nonneg hy
  have hp := M.earlyFactor_pos j y
  have hm := M.mass
  have he := M.energyBound_pos
  apply l2_of_quad (mul_pos M.earlyDisp_pos hp).le
  filter_upwards [h,hu,quad_amp_complexify X.1] with ξ hx hq h1
  rw [h1]
  change ‖(freqPair X ξ).1‖^2 ≤ _
  rw [hx,applySymbol]
  by_cases hξ : ξ ∈ bandSet d j
  · have hb := M.early_frequency hξ hy
    let v := CPlane.lift (M.evolve (time y) ξ) (ampPair u ξ)
    have hw : M.omega (time y) ξ/M.m * ‖v.1‖^2 ≤ M.energyBound * quad (ampPair u ξ) :=
      le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg ‖v.2‖)
        (mul_pos hm (M.omega_pos ht ξ)).le)) (M.cost_evolve ht ξ _)
    have hf := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*M.earlyFactor j y*M.m by positivity)
    have hv : 1 ≤ 4*M.earlyFactor j y*M.m*(M.omega (time y) ξ/M.m) := by
      rw [mul_assoc,mul_div_cancel₀ _ hm.ne']
      exact hb
    exact (le_mul_of_one_le_left (sq_nonneg _) hv).trans (by
      rw [mul_assoc]
      exact hf.trans_eq (by unfold earlyDisp; ring))
  · simp [hq hξ,quad]

theorem Spectral.first_force {F : RField d} (h : M.Spectral (time y) u (0,F))
    (hy : 0 ≤ y) (hf : OnBand j (complexify F)) :
    ‖u‖ ≤ √(M.earlySource*M.earlyFactor j y) * ‖F‖ := by
  rw [← norm_complexify F]
  have ht := time_nonneg hy
  have hp := M.earlyFactor_pos j y
  have hm := M.mass
  have he := M.energyBound_pos
  apply l2_of_quad (mul_pos M.earlySource_pos hp).le
  filter_upwards [h.inverse ht,hf,quad_amp_complexify F,Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with ξ hx hq h1 h0
  rw [h1,hx,applySymbol]
  refine (M.quad_identify ht ξ _).trans ?_
  simp only [cost,freqPair,map_zero,h0,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_add]
  by_cases hξ : ξ ∈ bandSet d j
  · have hb := M.early_frequency hξ hy
    have hw := M.omega_pos ht ξ
    unfold earlySource
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (‖FT (complexify F) ξ‖))]
  · rw [hq hξ]
    simp

end FLRW.Model
