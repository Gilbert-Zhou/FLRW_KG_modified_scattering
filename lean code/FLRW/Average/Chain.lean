import FLRW.Average.TangentBound
import FLRW.Average.Harmonic

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t q L : ℝ} {p : ℝ → ℝ} {u w : CField d} {a : Amplitude d}

def primitiveSlope (p q : ℝ) (u w : CField d) :=
  M.derivativeField p u w + q • (M.fastField p u-M.meanField u)

lemma primitiveSlope_ae (p q : ℝ) (hu : Bounded u) (w : CField d) :
    ∀ᵐ x ∂volume, M.primitiveSlope p q u w x =
      M.KD (u x) p (w x) + q • M.oscillatory (u x) p := by
  filter_upwards [Lp.coeFn_add (M.derivativeField p u w) (q • (M.fastField p u-M.meanField u)),
    Lp.coeFn_smul q (M.fastField p u-M.meanField u),M.derivativeField_ae p hu w,
    M.primitive_time_ae p hu] with x h1 h2 h3 h4
  simp only [primitiveSlope,h1,h2,Pi.add_apply,Pi.smul_apply,h3,h4]

lemma primitive_tangent (hu : Bounded u) (hw : Bounded w) (hp : HasDerivAt p q t) :
    HasDerivAt (fun y => M.primitiveField (p y) (u+(y-t) • w))
      (M.primitiveSlope (p t) q u w) t := by
  let A := M.primitiveConst*M.p*(supNorm u+supNorm w)^M.k
  let B := M.oscillatoryConst*(supNorm u)^M.k*(|q|+1)
  let f := fun (y : ℝ) (x : Space d) => M.K (u x+(y-t) • w x) (p y)
  refine lp_deriv (f := f) ?_ ?_
    (((Lp.memLp w).norm.const_mul A).add ((Lp.memLp u).norm.const_mul B)) ?_
  · intro y
    have hb := (hu.add (hw.smul (y-t))).1
    filter_upwards [M.primitiveField_ae (p y) hb,Lp.coeFn_add u ((y-t) • w),
      Lp.coeFn_smul (y-t) w] with x he h1 h2
    simp only [he,h1,h2,Pi.add_apply,Pi.smul_apply,f]
  · filter_upwards [M.primitiveSlope_ae (p t) q hu w] with x hx
    have hd : HasDerivAt (fun y : ℝ => u x + (y-t) • w x) (w x) t := by
      simpa only [one_smul] using
        (((hasDerivAt_id' t).sub_const t).smul_const (w x)).const_add (u x)
    rw [hx]
    simpa only [sub_self,zero_smul,add_zero] using M.K_chain hd hp
  · filter_upwards [(near_abs_sub t).filter_mono nhdsWithin_le_nhds,slope_bound_near hp] with y hy hq
    filter_upwards [hu.ae_le,hw.ae_le] with x hx hw'
    simp only [f,sub_self,zero_smul,add_zero]
    exact M.K_affine_bound hx hw' hy hq

theorem primitive_deriv (hu : HasDerivAt a w t) (hw : Bounded w)
    (hb : ∀ᶠ y in 𝓝 t, Bounded (a y) ∧ supNorm (a y) ≤ L) (hp : HasDerivAt p q t) :
    HasDerivAt (fun y => M.primitiveField (p y) (a y))
      (M.primitiveSlope (p t) q (a t) w) t := by
  have hx := hb.self_of_nhds
  refine tangent_transfer (C := M.primitiveConst*M.p*(L+supNorm w)^M.k) hu
    (M.primitive_tangent hx.1 hw hp) (by simp) ?_
  filter_upwards [hb,near_abs_sub t] with y hy ht
  have h := hx.1.affine hw ht
  exact M.prim_lipschitz (p y) hy.1 (hy.2.trans (le_add_of_nonneg_right (supNorm_nonneg _)))
    h.1 (h.2.trans (add_le_add hx.2 le_rfl))

end FLRW.Model
