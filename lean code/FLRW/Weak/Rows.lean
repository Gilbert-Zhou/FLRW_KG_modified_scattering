import FLRW.Weak.ProjectedData
import FLRW.Weak.Variation

/-! Write the spectral first order system in physical rows before time integration. -/
noncomputable section
open MeasureTheory Set Filter
namespace FLRW
variable {d : ℕ}

theorem cutU_ae (N : ℕ) (u : RField d) :
    cutU N u =ᵐ[volume] (cutSet d N).indicator (fun ξ => (FT (complexify u) ξ,0)) := by
  have h1 : inL (realFT u) =ᵐ[volume] fun ξ => (FT (complexify u) ξ,0) :=
    (ContinuousLinearMap.inl ℝ ℂ ℂ).coeFn_compLp' _
  refine (cutoff_ae N (inL (realFT u))).trans ?_
  filter_upwards [h1] with ξ he
  by_cases h : ξ ∈ cutSet d N <;> simp [he,h]

theorem cutV_ae (N : ℕ) (u : RField d) :
    cutV N u =ᵐ[volume] (cutSet d N).indicator (fun ξ => (0,FT (complexify u) ξ)) := by
  have h1 : inR (realFT u) =ᵐ[volume] fun ξ => (0,FT (complexify u) ξ) :=
    (ContinuousLinearMap.inr ℝ ℂ ℂ).coeFn_compLp' _
  refine (cutoff_ae N (inR (realFT u))).trans ?_
  filter_upwards [h1] with ξ he
  by_cases h : ξ ∈ cutSet d N <;> simp [he,h]

namespace Model
variable (M : Model d) {t : ℝ}

theorem lift_generator (ht : 0 ≤ t) (ξ : Space d) (z : CPlane) :
    CPlane.lift (M.generator t ξ) z =
      (z.2,0) + (M.speedSq t • ((0,(-‖ξ‖^2) • z.1) : CPlane) -
        M.potential t • ((0,z.1) : CPlane)) := by
  have hre (r : ℝ) (w : ℂ) : (r • w).re = r * w.re := Complex.reCLM.map_smul r w
  have him (r : ℝ) (w : ℂ) : (r • w).im = r * w.im := Complex.imCLM.map_smul r w
  apply CPlane.ext_re_im <;>
    simp only [CPlane.re_lift,CPlane.im_lift,map_add,map_sub,map_smul,generator_apply,
      M.stiffness_eq ht] <;>
    simp only [CPlane.re_apply,CPlane.im_apply,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,
      Complex.zero_re,Complex.zero_im,hre,him,smul_eq_mul] <;>
    ext <;> simp only <;> ring

theorem trunc_generator (N : ℕ) (ht : 0 ≤ t) (u : Data d) :
    trunc N M.generator t (dataFT u) =
      cutU N u.2 + (M.speedSq t • cutD N u.1 - M.potential t • cutV N u.1) := by
  apply Lp.ext
  filter_upwards [trunc_ae N M.generator_cont ht (dataFT u),dataFT_ae u,
    cutU_ae N u.2,cutV_ae N u.1,cutD_ae N u.1,Lp.coeFn_smul (M.speedSq t) (cutD N u.1),
    Lp.coeFn_smul (M.potential t) (cutV N u.1),
    Lp.coeFn_sub (M.speedSq t • cutD N u.1) (M.potential t • cutV N u.1),
    Lp.coeFn_add (cutU N u.2) (M.speedSq t • cutD N u.1 - M.potential t • cutV N u.1)]
    with ξ h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases h : ξ ∈ cutSet d N
  · simp only [h1,h9,h8,h6,h7,h3,h4,h5,h2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      indicator_of_mem h,M.lift_generator ht,freqPair]
  · simp only [h1,h9,h8,h6,h7,h3,h4,h5,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      indicator_of_notMem h,smul_zero,sub_zero,add_zero]

theorem trunc_rhs (N : ℕ) (ht : 0 ≤ t) (u : Data d) (F : RField d) :
    trunc N M.generator t (dataFT u) + cutoff N (dataFT (0,F)) =
      cutU N u.2 + (cutD N (M.speedSq t • u.1) + cutV N (F - M.potential t • u.1)) := by
  rw [M.trunc_generator N ht,cut_data,map_sub,map_smul,map_smul]
  simp only [map_zero,zero_add]
  abel

theorem cutEquation_iff {I : Set ℝ} (hI : OrdConnected I) (hp : I ⊆ forwardTime)
    (u : Path d) (f : ℝ → RField d) (N : ℕ) :
    M.CutEquation I u f N ↔ PrimitiveOn I
      (fun t => cutU N (u t).1 + cutV N (u t).2)
      (fun t => cutU N (u t).2 + (cutD N (M.speedSq t • (u t).1) +
        cutV N (f t - M.potential t • (u t).1))) :=
  ⟨fun h => PrimitiveOn.congr hI h (fun _ _ => (cut_data _ _).symm)
    (fun _ ht => (M.trunc_rhs N (hp ht) _ _).symm),
   fun h => PrimitiveOn.congr hI h (fun _ _ => cut_data _ _)
    (fun _ ht => M.trunc_rhs N (hp ht) _ _)⟩

end Model
end FLRW
