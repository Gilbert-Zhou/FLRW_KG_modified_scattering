import FLRW.Analysis.Difference
import FLRW.Analysis.LpDerivative

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

/-- Directional derivative in the L² space, with no restriction on the direction. -/
def dirGrad (G : Fin d → CField d) (z : Space d) : CField d :=
  ∑ i, z i • G i

lemma dirGrad_ae (G : Fin d → CField d) (z : Space d) :
    (dirGrad G z : Space d → ℂ) =ᵐ[volume] fun x => ∑ i, (z i : ℂ)*G i x := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => z i • G i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (z i) (G i))] with x h1 h2
  rw [dirGrad,h1,Finset.sum_apply]
  simp only [h2,Pi.smul_apply,Complex.real_smul]

lemma WeakGradient.dir_ft (hu : WeakGradient u G) (z : Space d) :
    (FT (dirGrad G z) : Space d → ℂ) =ᵐ[volume]
      fun ξ => Complex.I * (inner ℝ ξ z : ℂ) * FT u ξ := by
  have he : FT (dirGrad G z) = dirGrad (fun i => FT (G i)) z := by
    simp only [dirGrad,map_sum,FT_real_smul]
  rw [he]
  filter_upwards [dirGrad_ae (fun i => FT (G i)) z,ae_all_iff.mpr hu.spec] with ξ h1 h2
  rw [h1,PiLp.inner_apply]
  simp only [Real.inner_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,
    Finset.sum_mul,h2,gradSymbol]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma phasor_shift_deriv (t b : ℝ) : HasDerivAt (fun r : ℝ => phasor (r*b))
    (phasor (t*b)*(Complex.I*(b:ℂ))) t := by
  have he := ((((hasDerivAt_id' t).mul_const b).ofReal_comp).mul_const Complex.I).cexp
  simpa only [one_mul,phasor,mul_comm (b:ℂ) Complex.I] using he

lemma WeakGradient.shift_deriv (hu : WeakGradient u G) (z : Space d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => move (r • z) u) (move (t • z) (dirGrad G z)) t := by
  let F := fun (r : ℝ) (ξ : Space d) => phasor (r * inner ℝ ξ z) * FT u ξ
  have h : HasDerivAt (fun r : ℝ => FT (move (r • z) u))
      (FT (move (t • z) (dirGrad G z))) t := by
    refine lp_deriv (f:=F) ?_ ?_ (Lp.memLp (FT (dirGrad G z))).norm ?_
    · intro r
      simpa only [F,inner_smul_right] using move_ft (r • z) u
    · filter_upwards [move_ft (t • z) (dirGrad G z),hu.dir_ft z] with ξ h1 h2
      rw [h1,h2,inner_smul_right]
      simpa only [F,mul_assoc] using (phasor_shift_deriv t (inner ℝ ξ z)).mul_const (FT u ξ)
    filter_upwards with r
    filter_upwards [hu.dir_ft z] with ξ hξ
    unfold F
    rw [← sub_mul,norm_mul,hξ,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    refine (mul_le_mul_of_nonneg_right (phasor_lipschitz _ _) (norm_nonneg _)).trans_eq ?_
    rw [← sub_mul,abs_mul,mul_assoc,Real.norm_eq_abs]
  have h1 := (FT.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun r : ℝ => FT.symm (FT (move (r • z) u)))
    (FT.symm (FT (move (t • z) (dirGrad G z)))) t at h1
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h1

end FLRW
