import FLRW.Periodic.Lift
open Set Filter Topology FLRW Taylor
#check HasDerivAt.clm_comp
#check HasDerivAt.clm_apply
#check HasDerivAt.smul_const
#check ContinuousLinearMap.opNorm_comp_le
#print axioms HasDerivAt.clm_comp
#print axioms HasDerivAt.clm_apply
#print axioms HasDerivAt.smul_const
#print axioms ContinuousLinearMap.opNorm_comp_le
example {f g : ℝ → Der} {A B : Der} {x : ℝ} (h : HasDerivAt f A x)
    (k : HasDerivAt g B x) : HasDerivAt (fun t => (f t).comp (g t))
    (A.comp (g x)+(f x).comp B) x := h.clm_comp k
