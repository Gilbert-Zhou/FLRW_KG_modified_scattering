import FLRW.Window.Frequency

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}

def slideSymbol (M : Model d) (j : ℕ) (y : ℝ) (ξ : Space d) :=
  phasor (M.slideAngle j y ξ)

def slideTangent (M : Model d) (j : ℕ) (y : ℝ) (ξ : Space d) :=
  M.slideSymbol j y ξ * ((M.detune j y (clippedRad j ξ):ℂ) * Complex.I)

def slide (M : Model d) (j : ℕ) (y : ℝ) : ROp d :=
  asReal d (fm (M.slideSymbol j y))

def slideRate (M : Model d) (j : ℕ) (y : ℝ) : ROp d :=
  asReal d (fm (M.slideTangent j y))

lemma slideSymbol_bound (M : Model d) (j : ℕ) (y : ℝ) :
    MultBound (M.slideSymbol j y) 1 :=
  ⟨(phasor_cont.comp (M.slideAngle_cont j y)).aestronglyMeasurable,
    .of_forall (fun _ => (phasor_norm _).le)⟩

lemma slideTangent_bound (M : Model d) (j : ℕ) (y : ℝ) :
    MultBound (M.slideTangent j y) (M.oscScale j y * M.omegaHi) := by
  have h := (M.detune_cont j).comp ((continuous_const (y:=y)).prodMk (clippedRad_cont d j))
  simp only [Function.comp_def,Function.uncurry] at h
  have h1 := phasor_cont.comp (M.slideAngle_cont j y)
  have h2 := (Complex.continuous_ofReal.comp h).mul (continuous_const (y:=Complex.I))
  refine ⟨(h1.mul h2).aestronglyMeasurable,?_⟩
  filter_upwards with ξ
  have hp := M.oscScale_pos j y
  rw [slideTangent,slideSymbol,norm_mul,phasor_norm,one_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,detune,Real.norm_of_nonneg (mul_nonneg hp.le (M.normOmega_nn j y _))]
  exact mul_le_mul_of_nonneg_left (M.normOmega_hi j y (clippedRad_range j ξ)) hp.le

lemma slide_isometry (M : Model d) (j : ℕ) (y : ℝ) (u : CField d) :
    ‖M.slide j y u‖ = ‖u‖ :=
  fm_unit (M.slideSymbol_bound j y) (fun _ => phasor_norm _) u

lemma slideRate_le (M : Model d) (j : ℕ) (y : ℝ) :
    ‖M.slideRate j y‖ ≤ M.oscScale j y * M.omegaHi := by
  rw [slideRate,asReal_norm]
  exact (M.slideTangent_bound j y).fm_norm (mul_pos (M.oscScale_pos _ _) M.omegaHi_pos).le

theorem slide_deriv (M : Model d) (j : ℕ) (y : ℝ) :
    HasDerivAt (M.slide j) (M.slideRate j y) y := by
  let F := fun t r => phasor (M.turnAngle j t r)
  let G := fun t r => F t r * ((M.detune j t r:ℂ) * Complex.I)
  have hg : Continuous (Function.uncurry G) := (phasor_cont.comp (M.turnAngle_cont j)).mul
    ((Complex.continuous_ofReal.comp (M.detune_cont j)).mul continuous_const)
  have hd (t r : ℝ) : HasDerivAt (fun x => F x r) (G t r) t :=
    (((M.turnAngle_deriv j t r).ofReal_comp).mul_const Complex.I).cexp
  have h := fm_deriv (f:=M.slideSymbol j) (g:=M.slideTangent j) (t:=y)
    (h:=fun ξ => phasor (M.linearPhase 0 ξ)) (F:=F) (G:=G)
    isCompact_Icc (clippedRad_range (d:=d) j) hg hd
    (fun t => ⟨_,M.slideSymbol_bound j t⟩) ⟨_,M.slideTangent_bound j y⟩
    (fun _ _ => phasor_add _ _) (fun ξ => by
      unfold G F slideTangent slideSymbol slideAngle
      rw [phasor_add,mul_assoc]) (fun _ => phasor_norm _)
  exact (asReal d).hasFDerivAt.comp_hasDerivAt y h

end FLRW.Model
