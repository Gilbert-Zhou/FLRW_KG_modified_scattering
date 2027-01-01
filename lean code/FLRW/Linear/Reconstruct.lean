import FLRW.Linear.ComplexPlane
import FLRW.PairEnergy
import FLRW.Linear.Joint

/-! Synthesis of real pairs from measurable Hermitian symbols in the L² range. -/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace FLRW
variable {d : ℕ}

theorem CPlane.lift_star (A : Mat₂) (z : CPlane) :
    CPlane.starPair (CPlane.lift A z) = CPlane.lift A (CPlane.starPair z) := by
  have hr (w : CPlane) : CPlane.re (CPlane.starPair w) = CPlane.re w := by
    simp [CPlane.starPair,CPlane.re_apply]
  have hi (w : CPlane) : CPlane.im (CPlane.starPair w) = - CPlane.im w := by
    simp [CPlane.starPair,CPlane.im_apply]
  apply CPlane.ext_re_im <;> simp [hr,hi]

def applySymbol (A : Space d → Mat₂) (f : Space d → CPlane) (ξ : Space d) :=
  CPlane.lift (A ξ) (f ξ)

theorem PairHermitian.apply {f : Space d → CPlane} {A : Space d → Mat₂}
    (hf : PairHermitian f) (hA : ∀ ξ, A (-ξ) = A ξ) :
    PairHermitian (applySymbol A f) := by
  filter_upwards [hf] with ξ h
  simp only [applySymbol,hA,CPlane.lift_star,h]

theorem measurable_applySymbol {A : Space d → Mat₂} {f : Space d → CPlane}
    (hA : Continuous A) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (applySymbol A f) volume := by
  have h := (CPlane.lift_continuous.comp hA).aestronglyMeasurable (μ := volume)
  have hc : Continuous (fun p : (CPlane →L[ℝ] CPlane) × CPlane => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.comp_aestronglyMeasurable (h.prodMk hf)

def PairL2 (f : Space d → CPlane) : Prop :=
  MemLp (fun ξ => (f ξ).1) 2 volume ∧ MemLp (fun ξ => (f ξ).2) 2 volume

theorem pairL2_of_quad {f : Space d → CPlane} (hf : AEStronglyMeasurable f volume)
    (hi : Integrable (fun ξ => quad (f ξ))) : PairL2 f := by
  constructor
  · rw [memLp_two_iff_integrable_sq_norm hf.fst]
    apply hi.mono' (hf.fst.norm.pow 2)
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact sq_fst_le_quad _
  · rw [memLp_two_iff_integrable_sq_norm hf.snd]
    apply hi.mono' (hf.snd.norm.pow 2)
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact sq_snd_le_quad _

def realSignal {f : Space d → ℂ} (hf : MemLp f 2 volume) : RField d :=
  realPart (FT.symm (hf.toLp f))

theorem realSignal_spec {f : Space d → ℂ} (hf : MemLp f 2 volume) (hs : Hermitian f) :
    FT (complexify (realSignal hf)) =ᵐ[volume] f := by
  have he := hf.coeFn_toLp
  have h : Hermitian (hf.toLp f) := by
    filter_upwards [he,ae_neg he,hs] with ξ hξ hξ' h0
    rw [hξ',hξ,h0]
  rw [realSignal,of_hermitian _ h]
  exact he

def reconstruct {f : Space d → CPlane} (hf : PairL2 f) : Data d :=
  (realSignal hf.1,realSignal hf.2)

theorem reconstruct_spec {f : Space d → CPlane} (hf : PairL2 f) (hs : PairHermitian f) :
    freqPair (reconstruct hf) =ᵐ[volume] f := by
  have h1 := realSignal_spec hf.1 (hs.mono fun _ h => congrArg Prod.fst h)
  have h2 := realSignal_spec hf.2 (hs.mono fun _ h => congrArg Prod.snd h)
  filter_upwards [h1,h2] with ξ hx hy
  exact Prod.ext hx hy

theorem ampPair_ext {w v : CField d} (h : ampPair w =ᵐ[volume] ampPair v) : w = v := by
  have he : unpack w = unpack v := freqPair_ext h
  simpa only [pack_unpack] using congrArg pack he

theorem reconstruct_amplitude {f : Space d → CPlane} (hf : PairL2 f) (hs : PairHermitian f) :
    ampPair (pack (reconstruct hf)) =ᵐ[volume] f := by
  rw [ampPair,unpack_pack]
  exact reconstruct_spec hf hs

end FLRW
