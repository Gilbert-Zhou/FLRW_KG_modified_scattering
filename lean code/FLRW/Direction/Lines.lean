import FLRW.Direction.Sections

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

lemma WeakGradient.shift_formula (hg : WeakGradient W G) (hw : Rep W w) (z : Space d)
    (ht : 0 ≤ t) :
    ∀ᵐ x ∂volume, w (x+t • z)-w x = ∫ r in (0:ℝ)..t, dirGrad G z (x+r • z) := by
  have hc (u : CField d) : Continuous (fun r : ℝ => move (r • z) u) :=
    (move_continuous u).comp (continuous_id.smul continuous_const)
  have hi := (hc (dirGrad G z)).intervalIntegrable 0 t (μ:=volume)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hc W).continuousOn (fun r _ => hg.shift_deriv z r) hi
  rw [intervalIntegral.integral_of_le ht] at hh
  have h0 := integral_shift_ae (μ:=volume.restrict (Ioc 0 t)) (dirGrad G z) z
    (hi.1)
  rw [hh] at h0
  filter_upwards [h0,Lp.coeFn_sub (move (t • z) W) (move ((0:ℝ) • z) W),
    move_rep (t • z) hw.2,move_rep ((0:ℝ) • z) hw.2] with x hx hx1 hx2 hx3
  rw [hx1,Pi.sub_apply,hx2,hx3,zero_smul,add_zero] at hx
  rw [intervalIntegral.integral_of_le ht]
  exact hx

lemma WeakGradient.line_formula (hg : WeakGradient W G) (hw : Rep W w) (z : Space d) :
    ∀ᵐ x ∂volume, IntervalIntegrable (fun r : ℝ => dirGrad G z (x+r • z)) volume 0 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, w (x+t • z)-w x = ∫ r in (0:ℝ)..t, dirGrad G z (x+r • z) := by
  let I := Icc (0:ℝ) 1
  have : Nonempty I := ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩⟩
  have hd := TopologicalSpace.denseRange_denseSeq I
  have hs : ∀ᵐ x ∂volume, ∀ n, w (x+(TopologicalSpace.denseSeq I n : ℝ) • z)-w x =
      ∫ r in (0:ℝ)..(TopologicalSpace.denseSeq I n : ℝ), dirGrad G z (x+r • z) :=
    ae_all_iff.mpr fun n => hg.shift_formula hw z (TopologicalSpace.denseSeq I n).property.1
  filter_upwards [hs,shift_fibres (μ:=volume.restrict I) (dirGrad G z) z] with x hx hi
  have h : IntegrableOn (fun r : ℝ => dirGrad G z (x+r • z)) (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]; exact hi
  have h1 : ContinuousOn (fun t : ℝ => w (x+t • z)-w x) I :=
    ((hw.1.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).continuousOn
  have h2 := intervalIntegral.continuousOn_primitive_interval h
  rw [uIcc_of_le zero_le_one] at h2
  have he := hd.equalizer (continuousOn_iff_continuous_restrict.mp h1)
    (continuousOn_iff_continuous_restrict.mp h2) (funext hx)
  exact ⟨h.intervalIntegrable,fun t ht => congrFun he ⟨t,ht⟩⟩

lemma WeakGradient.lines (hg : WeakGradient W G) (hw : Rep W w) (z : Space d) :
    ∀ᵐ x ∂volume, ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (fun r : ℝ => w (x+r • z)) (dirGrad G z (x+t • z)) t := by
  filter_upwards [hg.line_formula hw z] with x hx
  filter_upwards [hx.1.ae_hasDerivAt_integral] with t ht h
  rw [uIcc_of_le zero_le_one] at ht
  have h1 := (ht (Ioo_subset_Icc_self h) 0 (left_mem_Icc.mpr zero_le_one)).add_const (w x)
  apply h1.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with r hr
  rw [← hx.2 r (Ioo_subset_Icc_self hr),sub_add_cancel]

end FLRW
