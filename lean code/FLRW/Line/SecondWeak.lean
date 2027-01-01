import FLRW.Line.Weak

/-! Realization of first and second pure partials on a fixed family of lines. -/
noncomputable section
open MeasureTheory
namespace FLRW
variable {d : ℕ} {i : Fin d} {u : CField d} {f g b : Space d → ℂ}
    {G : Fin d → CField d} {D : Fin d → Fin d → CField d}

theorem WeakGradient.pure_two (hu : WeakGradient u G) (hv : ∀ i, WeakGradient (G i) (D i)) :
    PureDerivs 2 u (fun i => D i i) := by
  apply pure_iff_fourier.mpr
  intro i
  filter_upwards [hu.spec i,(hv i).spec i] with ξ hx hy
  rw [hy,gradSymbol,hx,gradSymbol,pureSymbol,sq,mul_assoc]

theorem LineDeriv.pure_first (h : LineDeriv i f g) (hf : Rep u f) (hg : Continuous g)
    (hm : MemLp g 2 volume) (hu : InH 1 0 u) :
    ∃ V, PureDerivs 1 u V ∧ Rep (V i) g :=
  ⟨_,pure_one_iff.mpr (gradient_spec hu),h.gradient_rep hf hg hm (gradient_spec hu)⟩

theorem LineDeriv.pure_second (h : LineDeriv i f g) (h' : LineDeriv i g b)
    (hf : Rep u f) (hg : Continuous g) (hm : MemLp g 2 volume)
    (hb : Continuous b) (hm' : MemLp b 2 volume) (hu : InH 2 0 u) :
    ∃ V, PureDerivs 2 u V ∧ Rep (V i) b := by
  have hu' := hu.mono (by norm_num : (1:ℝ) ≤ 2) le_rfl
  have hG := gradient_spec hu'
  have hH (j : Fin d) : InH 1 0 (gradient hu' j) :=
    (hG.derivative_bound (s := 1) (r := 0) (by norm_num; exact hu) j).1
  have hD (j : Fin d) := gradient_spec (hH j)
  exact ⟨_,hG.pure_two hD,h'.gradient_rep (h.gradient_rep hf hg hm hG) hb hm' (hD i)⟩

end FLRW
