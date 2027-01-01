import FLRW.Partition.Moment

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff FourierTransform
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {s b r C : ℝ} {j : ℕ} {f g : CField d} {ξ : Space d}


theorem orbit_integrable (j : ℕ) (u : CField d) :
    Integrable (fun x => P.kernel j x • move x u) := by
  refine ((P.kernel_integrable j).norm.mul_const ‖u‖).mono'
    ((P.kernel_cont j).smul (move_continuous u)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul,(move x).norm_map]

theorem kernel_swap (j : ℕ) (v g : CField d) :
    (∫ x, ∫ ξ, phasor (inner ℝ ξ x) * (↑(P.kernel j x) * inner ℂ (g ξ) (v ξ))) =
       ∫ ξ, ↑(P.symbol j ξ) * inner ℂ (g ξ) (v ξ) := by
  let w (x ξ : Space d) := phasor (inner ℝ ξ x) * (↑(P.kernel j x) * inner ℂ (g ξ) (v ξ))
  have hi := (P.kernel_integrable j).ofReal.mul_prod (L2.integrable_inner (𝕜 := ℂ) g v)
  have hp : Continuous (fun z : Space d × Space d => phasor (inner ℝ z.2 z.1)) :=
    phasor_cont.comp (continuous_snd.inner continuous_fst)
  have ht : Integrable (Function.uncurry w) (volume.prod volume) := by
    refine hi.norm.mono' (hp.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [Function.uncurry,w,norm_mul,phasor_norm,one_mul]
    exact le_rfl
  rw [integral_integral_swap (f := w) ht]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [w,← mul_assoc,integral_mul_const,P.kernel_char]

theorem convolution (j : ℕ) (u : CField d) :
    P.project j u = ∫ x, P.kernel j x • move x u := by
  let T : CField d →L[ℂ] CField d := FT.toLinearIsometry.toContinuousLinearMap
  have hi := P.orbit_integrable j u
  have hf := T.integrable_comp hi
  apply FT.injective
  symm
  change T _ = _
  rw [← T.integral_comp_comm hi]
  apply ext_inner_left ℂ
  intro g
  rw [← integral_inner hf,L2.inner_def]
  refine Eq.trans ?_ ((P.kernel_swap j (FT u) g).trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [move_ft x u,Lp.coeFn_smul (P.kernel j x) (FT (move x u))] with ξ hx hs
    change inner ℂ (g ξ) (FT (P.kernel j x • move x u) ξ) = _
    rw [show FT (P.kernel j x • move x u) = P.kernel j x • FT (move x u) from
      (FT.restrictScalars ℝ).map_smul _ _,hs,Pi.smul_apply,hx,Complex.real_smul,
      ← smul_eq_mul (phasor _),← smul_eq_mul (↑(P.kernel j x) : ℂ),inner_smul_right,inner_smul_right]
    ring
  · apply integral_congr_ae
    filter_upwards [P.project_ae j u] with ξ hx
    rw [hx,Complex.real_smul,← smul_eq_mul (↑(P.symbol j ξ) : ℂ) (FT u ξ),inner_smul_right]

end FLRW.SquarePartition
