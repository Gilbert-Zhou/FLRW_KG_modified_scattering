import PDE.Analysis.Lp.Translation
import FLRW.Spaces
open MeasureTheory PDE.Analysis FLRW
#check translateL2
#check translateL2_ae_eq
#check continuous_translateL2
#check norm_translateL2
#check translateL2_neg_eq
#check translateL2_add
#print axioms translateL2
#print axioms translateL2_ae_eq
#print axioms continuous_translateL2
#print axioms norm_translateL2
#print axioms translateL2_neg_eq
#print axioms translateL2_add
example {d : ℕ} (h : Space d) (u : CField d) :
    (translateL2 ℂ (-h) u : Space d → ℂ) =ᵐ[volume] (fun x => u (x + h)) := by
  simpa only [sub_neg_eq_add] using translateL2_ae_eq ℂ (-h) u

example {d : ℕ} (u : CField d) : Continuous (fun y => translateL2 ℂ y u) :=
  continuous_translateL2 ℂ u
