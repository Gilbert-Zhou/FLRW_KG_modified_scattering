import FLRW.Weak.Coordinates
import FLRW.Weak.LaplaceTests

/-! The two coordinate injections and the bounded extension of the Laplacian. -/
noncomputable section
open Set MeasureTheory Filter
namespace FLRW
variable {d : ℕ}

def cutU (N : ℕ) : RField d →L[ℝ] PField d :=
  (cutoff N).comp (inL.comp realFT)

def cutV (N : ℕ) : RField d →L[ℝ] PField d :=
  (cutoff N).comp (inR.comp realFT)

def lapRow (_ : ℝ) (ξ : Space d) : Mat₂ := Plane.shear (-‖ξ‖^2)

theorem lapRow_cont :
    ContinuousOn (fun z : ℝ × Space d => lapRow z.1 z.2) (halfStrip (Space d)) :=
  Plane.shear_continuous.comp_continuousOn (continuousOn_snd.norm.pow 2).neg

def cutD (N : ℕ) : RField d →L[ℝ] PField d :=
  (trunc N lapRow 0).comp (inL.comp realFT)

theorem cut_data (N : ℕ) (u : Data d) :
    cutoff N (dataFT u) = cutU N u.1 + cutV N u.2 :=
  map_add (cutoff N) (inL (realFT u.1)) (inR (realFT u.2))

theorem cutD_ae (N : ℕ) (u : RField d) :
    cutD N u =ᵐ[volume] (cutSet d N).indicator
      (fun ξ => (0,(-‖ξ‖^2) • FT (complexify u) ξ)) := by
  have h1 : inL (realFT u) =ᵐ[volume] fun ξ => (FT (complexify u) ξ,0) :=
    (ContinuousLinearMap.inl ℝ ℂ ℂ).coeFn_compLp' _
  refine (trunc_ae N lapRow_cont le_rfl (inL (realFT u))).trans ?_
  filter_upwards [h1] with ξ hξ
  by_cases h : ξ ∈ cutSet d N
  · simp only [indicator_of_mem h,hξ]
    apply CPlane.ext_re_im
    · rw [CPlane.re_lift,lapRow,Plane.shear_apply,CPlane.re_apply,CPlane.re_apply]
      exact Prod.ext (Complex.zero_re.symm) (Complex.reCLM.map_smul _ _).symm
    · rw [CPlane.im_lift,lapRow,Plane.shear_apply,CPlane.im_apply,CPlane.im_apply]
      exact Prod.ext (Complex.zero_im.symm) (Complex.imCLM.map_smul _ _).symm
  · simp [h]

theorem cut_data_ae (N : ℕ) (u : Data d) :
    cutoff N (dataFT u) =ᵐ[volume] (cutSet d N).indicator (freqPair u) := by
  filter_upwards [cutoff_ae N (dataFT u),dataFT_ae u] with ξ h1 h2
  by_cases h : ξ ∈ cutSet d N <;> simp [h1,h2,h]

theorem cut_laplacian_iff (u y z : RField d) :
    (∀ N, cutoff N (dataFT (y,z)) = cutD N u) ↔ y = 0 ∧ WeakLaplace u z := by
  rw [weakLaplace_iff_FT]
  constructor
  · intro h
    have H : freqPair (y,z) =ᵐ[volume]
        fun ξ => (0,(-‖ξ‖^2) • FT (complexify u) ξ) := by
      apply cut_exhaust
      intro N
      have he := cut_data_ae N (y,z)
      rw [h] at he
      filter_upwards [he,cutD_ae N u] with ξ hx hy hN
      simpa only [indicator_of_mem hN] using hx.symm.trans hy
    refine ⟨?_,H.mono fun _ hξ => (congrArg Prod.snd hξ).symm⟩
    apply Function.LeftInverse.injective (g := realPart) realPart_complexify
    apply FT.injective
    rw [map_zero,map_zero]
    apply Lp.ext
    filter_upwards [H,Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with ξ h1 h2
    rw [h2]
    exact congrArg Prod.fst h1
  · rintro ⟨rfl,h⟩ N
    apply Lp.ext
    filter_upwards [cut_data_ae N (0,z),cutD_ae N u,h,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with ξ h1 h2 h3 h4
    rw [h1,h2]
    by_cases hh : ξ ∈ cutSet d N
    · rw [indicator_of_mem hh,indicator_of_mem hh,freqPair,h3,map_zero,map_zero,h4]
      rfl
    · rw [indicator_of_notMem hh,indicator_of_notMem hh]

theorem cutD_lap (N : ℕ) (u z : RField d) (h : WeakLaplace u z) :
    cutD N u = cutV N z := by
  rw [← (cut_laplacian_iff u 0 z).mpr ⟨rfl,h⟩ N,cut_data]
  simp

end FLRW
