import FLRW.ParameterFacts
import FLRW.EdSDefinitions

/-! The parameter and resonance computation used in Theorem 1.1. -/
noncomputable section
open Real Set MeasureTheory
namespace FLRW

theorem cos_cube_integral :
    (∫ x in (0:ℝ)..π/2, cos x ^ 3) = 2/3 := by
  let F := fun x : ℝ => sin x - sin x ^ 3 / 3
  have hd (x : ℝ) : HasDerivAt F (cos x ^ 3) x := by
    have hx := (hasDerivAt_sin x).sub (((hasDerivAt_sin x).pow 3).div_const 3)
    convert hx using 1
    push_cast
    nlinarith [congrArg (fun z => z * cos x) (sin_sq_add_cos_sq x)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Real.continuous_cos.pow 3).intervalIntegrable _ _)]
  norm_num [F]

variable {m lam : ℝ} (hm : 0 < m) (hl : lam ≠ 0)

theorem eds_kappa : (edsModel m lam hm hl).κ = edsKappa m lam := by
  change 2 * lam / (π * m) * (∫ x in (0:ℝ)..π/2, cos x ^ ((2:ℝ)+1)) = _
  have h : (2:ℝ) + 1 = ((3:ℕ):ℝ) := by norm_num
  simp_rw [h, Real.rpow_natCast]
  rw [cos_cube_integral, edsKappa]
  have hπ := Real.pi_pos
  field_simp
  ring

theorem eds_parameters :
    let M := edsModel m lam hm hl
    M.h = 1 ∧ M.β = 1 ∧ M.q = 0 ∧ M.k = 1 ∧ M.p = M.pc ∧ M.ν = 1/6 ∧
    M.Regular (9/4) ∧ Model.Suborder 3 (9/4) 2 ∧
    (9:ℝ)/4 + 1/2 = 11/4 ∧ (9:ℝ)/4 - 1/2 = 7/4 := by
  norm_num [edsModel, Model.h, Model.k, Model.β, Model.q, Model.pc,
    Model.ν, Model.Regular, Model.Suborder, min_def]

theorem eds_exponents :
    let M := edsModel m lam hm hl
    M.ρ (9/4) 0 = 1/3 ∧ M.ρ (9/4) (13/8) = 5/54 ∧ M.ρ (9/4) 2 = 1/27 ∧
    M.Rate (9/4) 2 (1/400) ∧ 1/4 < M.ρ (9/4) 0 - 3*(1/400) ∧
    1/16 < M.ρ (9/4) (13/8) - 3*(1/400) ∧ (13:ℝ)/8 < 9/4 - 1/2 := by
  let M := edsModel m lam hm hl
  have hn : M.ν = 1/6 := (eds_parameters hm hl).2.2.2.2.2.1
  have hρ (r : ℝ) : M.ρ (9/4) r = (1/6) * 2 * (1 - r / (9/4)) := by
    rw [Model.ρ, hn, min_eq_right (by norm_num : (2:ℝ) ≤ 9/4)]
  obtain ⟨a,b,c,d,e,f,g⟩ := eds_rates
  dsimp only [Model.Rate]
  simp only [show (edsModel m lam hm hl) = M from rfl, hρ]
  exact ⟨a,b,c,⟨by norm_num,d⟩,e,f,g⟩

end FLRW
