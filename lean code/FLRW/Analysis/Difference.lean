import FLRW.Analysis.Translation

/-! First coordinate difference quotients and their Fourier limits. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
variable {d : ℕ} {u : CField d} {G : Fin d → CField d}

def dq (i : Fin d) (h : ℝ) (u : CField d) : CField d :=
  h⁻¹ • (move (h • axis i) u - u)

theorem dq_rep {f : Space d → ℂ} (i : Fin d) (h : ℝ) (hf : f =ᵐ[volume] u) :
    (dq i h u : Space d → ℂ) =ᵐ[volume] fun x => h⁻¹ • (f (x + h • axis i) - f x) := by
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Lp.coeFn_sub (move (h • axis i) u) u,move_rep (h • axis i) hf,hf]
    with x hx h₁ h₂
  simp only [Pi.smul_apply,hx,Pi.sub_apply,h₁,h₂]

theorem dq_ae (i : Fin d) (h : ℝ) (u : CField d) :
    (dq i h u : Space d → ℂ) =ᵐ[volume] fun x => h⁻¹ • (u (x + h • axis i) - u x) :=
  dq_rep i h .rfl

def diffPhase (h a : ℝ) : ℂ := h⁻¹ • (phasor (h*a) - 1)

theorem diffPhase_limit (a : ℝ) :
    Tendsto (fun h => diffPhase h a) (𝓝[≠] 0) (𝓝 (Complex.I * (a:ℂ))) := by
  have hd : HasDerivAt (fun t => phasor (t*a)) (Complex.I * (a:ℂ)) 0 := by
    have he := ((((hasDerivAt_id' (0:ℝ)).mul_const a).ofReal_comp).mul_const Complex.I).cexp
    convert he using 1
    · rfl
    simp [mul_comm]
  simpa only [diffPhase,zero_add,zero_mul,show phasor 0 = 1 by simp [phasor]] using
    hd.tendsto_slope_zero

theorem diffPhase_bound (h a : ℝ) : ‖diffPhase h a‖ ≤ ‖a‖ := by
  by_cases hh : h = 0
  · simp [hh,diffPhase]
  have hp := phasor_lipschitz (h*a) 0
  rw [show phasor 0 = 1 by simp [phasor],sub_zero,abs_mul] at hp
  rw [diffPhase,norm_smul,norm_inv,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ |h|⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (abs_ne_zero.mpr hh) _)

theorem dq_ft (i : Fin d) (h : ℝ) (u : CField d) :
    (FT (dq i h u) : Space d → ℂ) =ᵐ[volume] fun ξ => diffPhase h (ξ i) * FT u ξ := by
  rw [dq,FT_real_smul,map_sub]
  filter_upwards [Lp.coeFn_smul h⁻¹ (FT (move (h • axis i) u) - FT u),
    Lp.coeFn_sub (FT (move (h • axis i) u)) (FT u),move_ft (h • axis i) u]
    with ξ h₁ h₂ h₃
  rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃]
  simp only [diffPhase,inner_smul_right,
    axis,EuclideanSpace.inner_single_right,conj_trivial,one_mul,smul_mul_assoc,sub_mul]

theorem dq_ft_bound (i : Fin d) (h : ℝ) (u : CField d) (ξ : Space d) :
    ‖diffPhase h (ξ i) * FT u ξ‖ ≤ ‖gradSymbol i u ξ‖ := by
  rw [norm_mul,gradSymbol_norm]
  exact mul_le_mul_of_nonneg_right (diffPhase_bound _ _) (norm_nonneg _)

theorem WeakGradient.dq_norm (hg : WeakGradient u G) (i : Fin d) (h : ℝ) :
    ‖dq i h u‖ ≤ ‖G i‖ := by
  rw [← FT.norm_map (G i),← FT.norm_map (dq i h u)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hg.spec i,dq_ft i h u] with ξ hx hy
  rw [hx,hy]
  exact dq_ft_bound _ _ _ _

theorem WeakGradient.dq_tendsto (hg : WeakGradient u G) (i : Fin d) :
    Tendsto (fun h => dq i h u) (𝓝[≠] 0) (𝓝 (G i)) := by
  have ht : Tendsto (fun h => FT (dq i h u)) (𝓝[≠] 0) (𝓝 (FT (G i))) := by
    refine tendsto_dom (.of_forall fun h => (dq_ft i h u).symm)
      (gradSymbol_mem hg.inH i).norm
      (.of_forall fun h => .of_forall fun ξ => dq_ft_bound _ _ _ _) ?_
    filter_upwards [hg.spec i] with ξ hξ
    rw [hξ]
    exact (diffPhase_limit (ξ i)).mul_const _
  simpa only [Function.comp_def,FT.symm_apply_apply] using
    ((FT.symm.continuous.tendsto _).comp ht)

end FLRW
