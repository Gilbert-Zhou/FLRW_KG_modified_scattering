import FLRW.Direction.Lines

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

/-- Closed tests in the spatial base point and proposed derivative avoid
uncountable intersections of merely measurable sets. -/
lemma line_derivative_borel (hw : Continuous w) (z : Space d) :
    MeasurableSet {p : Space d × ℂ |
      HasDerivAt (fun t : ℝ => w (p.1+t • z)) p.2 0} := by
  obtain ⟨S,hS⟩ := (𝓝[≠] (0:ℝ)).exists_antitone_basis
  let F := fun (p : Space d × ℂ) (t : ℝ) => slope (fun r : ℝ => w (p.1+r • z)) 0 t
  let E := fun (n m : ℕ) => {p : Space d × ℂ |
    ∀ t ∈ S m, dist (F p t) p.2 ≤ 1/((n:ℝ)+1)}
  have hE (n m : ℕ) : IsClosed (E n m) := by
    rw [show E n m = ⋂ t ∈ S m, {p : Space d × ℂ | dist (F p t) p.2 ≤ 1/((n:ℝ)+1)}
      by ext; simp [E]]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    unfold F
    simp only [slope_def_module]
    fun_prop
  have ht : {p : Space d × ℂ | HasDerivAt (fun t : ℝ => w (p.1+t • z)) p.2 0} =
      ⋂ n, ⋃ m, E n m := by
    ext p
    simp only [mem_ofPred_eq,hasDerivAt_iff_tendsto_slope,
      hS.1.tendsto_iff Metric.nhds_basis_closedBall_inv_nat_succ,
      true_implies,true_and,Metric.mem_closedBall,mem_iInter,mem_iUnion,E,F]
  rw [ht]
  exact MeasurableSet.iInter (fun n => MeasurableSet.iUnion fun m => (hE n m).measurableSet)

lemma ae_of_translated_lines {p : Space d → Prop} (hp : MeasurableSet {x | p x})
    (hh : ∀ᵐ x ∂volume, ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → p (x+t • z)) :
    ∀ᵐ x ∂volume, p x := by
  have hm : MeasurableSet {b : Space d × ℝ | b.2 ∈ Ioo (0:ℝ) 1 → p (b.1+b.2 • z)} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_Ioo.preimage measurable_snd).compl.union
      (hp.preimage (continuous_fst.add (continuous_snd.smul continuous_const)).measurable)
  have ht := (Measure.ae_ae_comm (p:=fun x t => t ∈ Ioo (0:ℝ) 1 → p (x+t • z)) hm).mp hh
  have : NeBot (ae (volume.restrict (Ioo (0:ℝ) 1))) := by
    apply ae_neBot.mpr
    simp
  obtain ⟨t,ht',hr⟩ := ((ae_restrict_of_ae (s:=Ioo (0:ℝ) 1) ht).and (ae_restrict_mem measurableSet_Ioo)).exists
  have hi := (measurePreserving_add_right volume (-(t • z))).quasiMeasurePreserving.ae ht'
  filter_upwards [hi] with x hx
  simpa only [neg_add_cancel_right] using hx hr

theorem WeakGradient.along (hg : WeakGradient W G) (hw : Rep W w) (z : Space d) :
    ∀ᵐ x ∂volume, HasDerivAt (fun t : ℝ => w (x+t • z)) (dirGrad G z x) 0 := by
  refine ae_of_translated_lines (z:=z) ?_ ?_
  · exact (line_derivative_borel hw.1 z).preimage
      (measurable_id.prodMk (Lp.stronglyMeasurable (dirGrad G z)).measurable)
  filter_upwards [hg.lines hw z] with x hx
  filter_upwards [hx] with t ht ht'
  have h1 := (ht ht').scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add t)
    (add_zero t).symm
  simpa only [Function.comp_def,one_smul,add_smul,add_assoc,id_eq] using h1

end FLRW
