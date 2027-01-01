import PDE.Analysis.Fourier.UnitaryNormalization
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

open PDE.Analysis.Fourier

#check unitaryFourierEquiv
#check unitaryFourierIntegral_eq_L2_ae
#check unitaryFourierIntegral_eq
#check unitaryFourierFactor_sq_cancel
#check norm_unitaryFourier
#check coe_unitaryFourier
#print axioms unitaryFourierEquiv
#print axioms unitaryFourierIntegral_eq_L2_ae
#print axioms unitaryFourierIntegral_eq
#print axioms unitaryFourierFactor_sq_cancel
#print axioms norm_unitaryFourier
#print axioms coe_unitaryFourier
#check ContractingWith.exists_fixedPoint
#check ContractingWith.fixedPoint_unique'
#check Real.zero_at_infty_fourier
#print axioms ContractingWith.exists_fixedPoint
#print axioms ContractingWith.fixedPoint_unique'
#print axioms Real.zero_at_infty_fourier
