import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
open Filter Topology Set
#check hasStrictFDerivAt_uncurry_coprod
#check hasDerivAt_iff_tendsto_slope
#check HasFDerivAt.comp_hasDerivAt
#check HasDerivAt.prodMk
#check Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
#print axioms hasStrictFDerivAt_uncurry_coprod
#print axioms hasDerivAt_iff_tendsto_slope
#print axioms HasFDerivAt.comp_hasDerivAt
#print axioms HasDerivAt.prodMk
#print axioms Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a : ℝ} {v : E}
    (h : HasDerivAt f v a) : Tendsto (slope f a) (𝓝[≠] a) (𝓝 v) :=
  hasDerivAt_iff_tendsto_slope.mp h
