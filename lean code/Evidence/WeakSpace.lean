import PDE.Analysis.Fourier.WeakDerivatives
import FLRW.Sobolev
open SobolevSpace FLRW
#check hasComplexWeakDerivativeOn_iff_unitaryFourier
#print axioms hasComplexWeakDerivativeOn_iff_unitaryFourier
#check hasComplexWeakDerivativeOn_iff_integral_identity
#print axioms hasComplexWeakDerivativeOn_iff_integral_identity
#check PDE.contDiff_top_iteratedPartialDeriv
#print axioms PDE.contDiff_top_iteratedPartialDeriv
#check hasCompactSupport_iteratedPartialDeriv
#print axioms hasCompactSupport_iteratedPartialDeriv
#check iteratedPartialDeriv_hasCompactSupport
#print axioms iteratedPartialDeriv_hasCompactSupport
example {d : ℕ} (i : Fin d) (ψ : Space d → ℝ) :
    PDE.iteratedPartialDeriv [i] ψ = partialR i ψ := rfl
example {d : ℕ} (f : CField d) : PDE.Analysis.Fourier.unitaryFourier f = FT f := rfl
