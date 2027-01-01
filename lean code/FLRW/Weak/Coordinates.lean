import FLRW.Weak.BallOp
import FLRW.Linear.Graph

/-! Continuous linear Fourier coordinates on pairs and their exhaustive projections. -/
noncomputable section
open Set MeasureTheory Filter
namespace FLRW
variable {d : ℕ}

def realFT : RField d →L[ℝ] CField d where
  toFun u := FT (complexify u)
  map_add' u v := by rw [map_add,map_add]
  map_smul' c u := by rw [map_smul,FT_real_smul]; rfl
  cont := FT.continuous.comp complexify.continuous

def inL : CField d →L[ℝ] PField d := (ContinuousLinearMap.inl ℝ ℂ ℂ).compLpL 2 volume
def inR : CField d →L[ℝ] PField d := (ContinuousLinearMap.inr ℝ ℂ ℂ).compLpL 2 volume

def dataFT : Data d →L[ℝ] PField d :=
  (inL.comp realFT).coprod (inR.comp realFT)

def ampFT : CField d →L[ℝ] PField d := dataFT.comp (realPart.prod (-imagPart))

theorem dataFT_ae (u : Data d) : dataFT u =ᵐ[volume] freqPair u := by
  change (inL (realFT u.1) + inR (realFT u.2) : PField d) =ᵐ[volume] freqPair u
  have h1 : inL (realFT u.1) =ᵐ[volume] fun ξ => (realFT u.1 ξ,0) :=
    (ContinuousLinearMap.inl ℝ ℂ ℂ).coeFn_compLp' _
  have h2 : inR (realFT u.2) =ᵐ[volume] fun ξ => (0,realFT u.2 ξ) :=
    (ContinuousLinearMap.inr ℝ ℂ ℂ).coeFn_compLp' _
  filter_upwards [h1,h2,Lp.coeFn_add (inL (realFT u.1)) (inR (realFT u.2))] with ξ hx hy he
  rw [he,Pi.add_apply,hx,hy,Prod.mk_add_mk,add_zero,zero_add]
  rfl

theorem ampFT_ae (w : CField d) : ampFT w =ᵐ[volume] ampPair w := dataFT_ae (unpack w)

theorem dataFT_injective : Function.Injective (dataFT (d := d)) := by
  intro x y h
  apply freqPair_ext
  exact (dataFT_ae x).symm.trans (h.symm ▸ dataFT_ae y : dataFT x =ᵐ[volume] freqPair y)

theorem ampFT_injective : Function.Injective (ampFT (d := d)) := by
  intro x y h
  apply ampPair_ext
  exact (ampFT_ae x).symm.trans (h.symm ▸ ampFT_ae y : ampFT x =ᵐ[volume] ampPair y)

@[simp] theorem CPlane.lift_zero (x : CPlane) : CPlane.lift 0 x = 0 :=
  CPlane.ext_re_im (by simp) (by simp)

def cutoff (N : ℕ) : PField d →L[ℝ] PField d :=
  BallMat.op (ContinuousMap.const _ (ContinuousLinearMap.id ℝ Plane) : BallMat d N)

theorem cutoff_ae (N : ℕ) (u : PField d) :
    cutoff N u =ᵐ[volume] (cutSet d N).indicator (u : Space d → CPlane) := by
  refine (BallMat.op_ae _ u).trans (.of_forall ?_)
  intro ξ
  by_cases h : ξ ∈ cutSet d N <;> simp [BallMat.extend,h]

theorem cut_exhaust {p : Space d → Prop}
    (h : ∀ N, ∀ᵐ ξ ∂volume, ξ ∈ cutSet d N → p ξ) : ∀ᵐ ξ ∂volume, p ξ := by
  filter_upwards [ae_all_iff.mpr h] with ξ hξ
  obtain ⟨N,hN⟩ := exists_nat_ge ‖ξ‖
  exact hξ N (mem_cutSet.mpr hN)

theorem cutoff_ext {u v : PField d} (h : ∀ N, cutoff N u = cutoff N v) : u = v := by
  apply Lp.ext
  apply cut_exhaust
  intro N
  have he := cutoff_ae N u
  rw [h N] at he
  filter_upwards [he,cutoff_ae N v] with ξ hx hy hxN
  simpa only [indicator_of_mem hxN] using hx.symm.trans hy

def trunc (N : ℕ) (A : ℝ → Space d → Mat₂) (t : ℝ) : PField d →L[ℝ] PField d :=
  BallMat.op (ballCurve N A t)

theorem trunc_ae {A : ℝ → Space d → Mat₂} (N : ℕ)
    (hc : ContinuousOn (fun z : ℝ × Space d => A z.1 z.2) (halfStrip (Space d)))
    {t : ℝ} (ht : 0 ≤ t) (u : PField d) :
    trunc N A t u =ᵐ[volume] (cutSet d N).indicator (fun ξ => CPlane.lift (A t ξ) (u ξ)) := by
  refine (BallMat.op_ae _ u).trans (.of_forall ?_)
  intro ξ
  by_cases h : ξ ∈ cutSet d N
  · simp only [BallMat.extend,dite_eq_left h,indicator_of_mem h,ballCurve_apply N hc ht]
  · simp [BallMat.extend,h]

theorem trunc_cutoff {A : ℝ → Space d → Mat₂} (N : ℕ)
    (hc : ContinuousOn (fun z : ℝ × Space d => A z.1 z.2) (halfStrip (Space d)))
    {t : ℝ} (ht : 0 ≤ t) (u : PField d) :
    trunc N A t (cutoff N u) = trunc N A t u := by
  apply Lp.ext
  filter_upwards [trunc_ae N hc ht (cutoff N u),trunc_ae N hc ht u,cutoff_ae N u]
    with ξ h1 h2 h3
  by_cases h : ξ ∈ cutSet d N <;> simp [h1,h2,h3,h]

end FLRW
