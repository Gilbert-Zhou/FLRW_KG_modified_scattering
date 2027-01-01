import FLRW.Evolution.Deriv
import FLRW.Analysis.HVariation

/-! The integral of the strong norm of the difference of the two sources.
The same argument applies on finite windows and on a short-range half-line. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r C R : ℝ} {I : Set ℝ} {a b : Amplitude d}

def variation (M : Model d) (s r : ℝ) (I : Set ℝ) (a b : Amplitude d) :=
  ∫ t, hNorm s r (M.cropped I a t-M.cropped I b t)

lemma Trajectory.crop_bound (ha : M.Trajectory s r I a)
    (hc : M.RhsControl s r C) (hA : ∀ t ∈ I, HBound s r (a t) R) (t : ℝ) :
    HBound s r (M.cropped I a t) (M.windowCost I C R t * R) := by
  unfold cropped windowCost
  by_cases ht : t ∈ I
  · simp only [indicator_of_mem ht]
    exact hc.bound (ha.sub ht) (hA _ ht)
  · simp only [indicator_of_notMem ht,zero_mul]
    exact ⟨inH_zero _ _,(hNorm_zero _ _).le⟩

lemma Trajectory.crop_integrable (ha : M.Trajectory s r I a)
    (hc : M.RhsControl s r C) (hF : IntegrableOn M.fade I)
    (hA : ∀ t ∈ I, HBound s r (a t) R) :
    HIntegrable (coerciveWeight_of_pos (ha.regular.pos M) r) (M.cropped I a) volume := by
  have hm := ha.conn.measurableSet
  have hi : Integrable (M.windowCost I C R) :=
    ((integrable_indicator_iff hm).mpr hF).mul_const _
  exact hIntegrable_of_bound _ ((aestronglyMeasurable_indicator_iff hm).mpr
    (ha.rhs_cont.aestronglyMeasurable hm)) (hi.mul_const R) (.of_forall (ha.crop_bound hc hA))

lemma Trajectory.crop_eq (ha : M.Trajectory s r I a) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (∫ t in x..y, M.cropped I a t) = a y-a x := by
  refine (intervalIntegral.integral_congr ?_).trans (ha.eq hx hy)
  intro t ht
  exact indicator_of_mem (ha.conn.uIcc_subset hx hy ht) (fun z => M.rhs z (a z))

theorem Trajectory.variation_limit {X : Type*} {L : Filter X} [L.IsCountablyGenerated]
    {A : X → Amplitude d} (hb : M.Trajectory s r I b)
    (hc : M.RhsControl s r C) (hF : IntegrableOn M.fade I)
    (hB : ∀ t ∈ I, HBound s r (b t) R)
    (ha : ∀ᶠ n in L, M.Trajectory s r I (A n) ∧ ∀ t ∈ I, HBound s r (A n t) R)
    (ht : ∀ t ∈ I, Tendsto (fun n => A n t) L (𝓝 (b t))) :
    Tendsto (fun n => M.variation s r I (A n) b) L (𝓝 0) := by
  have hi : Integrable (M.windowCost I C R) :=
    ((integrable_indicator_iff hb.conn.measurableSet).mpr hF).mul_const _
  have ht' : Tendsto (fun n => M.variation s r I (A n) b) L
      (𝓝 (∫ _t : ℝ, (0:ℝ))) := by
    unfold variation
    refine tendsto_integral_filter_of_dominated_convergence _
      ?_ ?_ ((hi.mul_const R).add (hi.mul_const R)) ?_
    · filter_upwards [ha] with n hn
      exact ((hn.1.crop_integrable hc hF hn.2).sub
        (hb.crop_integrable hc hF hB)).norm.aestronglyMeasurable
    · filter_upwards [ha] with n hn
      filter_upwards with t
      rw [Real.norm_eq_abs,abs_of_nonneg (hNorm_nonneg _ _ _)]
      exact ((hn.1.crop_bound hc hn.2 t).sub (hb.crop_bound hc hB t)).2
    · filter_upwards with t
      by_cases hi' : t ∈ I
      · simp only [cropped,indicator_of_mem hi']
        have hT : Tendsto (fun _ : X => t) L (𝓝[forwardTime] t) :=
          tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,.of_forall fun _ => hb.sub hi'⟩
        exact (M.rhs_strong hb.regular (hb.sub hi') hT (hB _ hi')
          (ha.mono fun _ hn => hn.2 _ hi') (ht _ hi')).tends
      · simp only [cropped,indicator_of_notMem hi',sub_zero,hNorm_zero]
        exact tendsto_const_nhds
  rwa [integral_zero] at ht'

end FLRW.Model
