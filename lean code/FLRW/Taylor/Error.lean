import FLRW.Taylor.Third

/-! Square integral of f(x+j z)-f(x)-jz f'(x) at every fixed real scale j. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d} {S : ℝ}

def remainder (i : Fin d) (f g : Space d → ℂ) (j : ℝ) (x : Space d) (z : ℝ) :=
  increment i (j*z) f x - (j*z) • g x

lemma remainder_cont (i : Fin d) (hf : Continuous f) (hg : Continuous g) (j : ℝ) :
    Continuous (Function.uncurry (remainder i f g j)) := by
  unfold Function.uncurry remainder increment
  fun_prop

lemma error_realizes (h : LineData i u f g b) (hu : InH 1 0 u) (j : ℝ) :
    Realizes i u (fun t => firstError (j*t)) (remainder i f g j) := by
  let G := gradient hu
  have hw : WeakGradient u G := gradient_spec hu
  have hg := h.first.gradient_rep h.rep h.cg h.mg hw
  intro z
  let r := j*z
  let v := stepDiff i u r
  refine ⟨v - r • G i,?_,?_⟩
  · refine EventuallyEq.trans ?_ (Lp.coeFn_sub v (r • G i)).symm
    filter_upwards [(increment_rep h.rep i r).2,hg.2,Lp.coeFn_smul r (G i)] with x hx he hs
    change increment i r f x - r • g x = (v - (r • G i : CField d) : Space d → ℂ) x
    simp only [v,Pi.sub_apply,hs,Pi.smul_apply,hx,he]
  rw [map_sub,FT_real_smul]
  filter_upwards [Lp.coeFn_sub (FT v) (r • FT (G i)),Lp.coeFn_smul r (FT (G i)),
    stepDiff_ft i u r,hw.spec i] with ξ hs ht he hx
  change FT v ξ = (phasor (r*ξ i)-1) * FT u ξ at he
  rw [hs,Pi.sub_apply,he,ht,Pi.smul_apply,hx,gradSymbol,Complex.real_smul,firstError,
    ← mul_assoc j z (ξ i),Complex.ofReal_mul (j*z)]
  unfold r
  ring

lemma remainder_upper (h : LineData i u f g b) (hu : InH S 0 u)
    (hs : 1 < S) (ht : S < 2) (j : ℝ) :
    energy S (remainder i f g j) ≤
      ENNReal.ofReal (moment firstError S * |j|^(2*S) * hNorm S 0 u^2) := by
  have hp := zero_lt_one.trans hs
  have he : kernel (fun t => firstError (j*t)) S 1 = kernel firstError S j := by
    funext z
    rw [kernel,kernel,mul_one,mul_comm j z]
  obtain ⟨hi,hm⟩ := section_integral hp error_zero (error_int hs ht) j
  have h' := (error_realizes h (hu.mono hs.le le_rfl) j).upper
    (remainder_cont i h.rep.1 h.cg j) hp
    (error_cont.comp (continuous_const.mul continuous_id))
    (by rw [mul_zero,error_zero]) (by rwa [he]) hu
  rwa [moment,he,hm] at h'

end FLRW.Taylor
