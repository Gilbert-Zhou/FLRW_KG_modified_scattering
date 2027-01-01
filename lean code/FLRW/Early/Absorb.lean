import FLRW.Band.FirstEnergy

noncomputable section
open Real Set Filter Topology
namespace FLRW.Early
variable {f : ℝ → ℝ} {L a b c e D x y p q r s T U : ℝ}

/-- Glue two ordered subinterval comparisons, then forget the ordering. -/
lemma patch (h1 : 0 ≤ a) (h2 : 0 ≤ b)
    (hl : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → |f y - f x| ≤ a)
    (hr : ∀ x y, T ≤ x → x ≤ y → y ≤ U → |f y - f x| ≤ b)
    (hx : x ∈ Icc 0 U) (hy : y ∈ Icc 0 U) : |f y-f x| ≤ a+b := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ U) : |f y-f x| ≤ a+b := by
    rcases le_total y T with hyt|hty
    · exact (hl x y hx hxy hyt).trans (le_add_of_nonneg_right h2)
    rcases le_total x T with hxt|htx
    · rw [show f y-f x = (f T-f x)+(f y-f T) by ring]
      exact (abs_add_le _ _).trans (add_le_add (hl x T hx hxt le_rfl) (hr T y le_rfl hty hy))
    exact (hr x y htx hxy hy).trans (le_add_of_nonneg_left h1)
  rcases le_total x y with hxy | hyx
  · exact h x y hx.1 hxy hy.2
  rw [abs_sub_comm]
  exact h y x hy.1 hyx hx.2

lemma drop_square (hy : 0 ≤ y) (hx : y ≤ D) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : D^2-y^2 ≤ c*D^2+e*D) : D-y ≤ c*D+e := by
  rcases (hy.trans hx).eq_or_lt with h0|h0
  · rw [← h0,mul_zero]
    linarith
  apply le_of_mul_le_mul_right _ h0
  nlinarith [mul_nonneg hy (sub_nonneg.mpr hx)]

lemma max_compare (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (he : 0 ≤ e) (h1 : x ≤ D) (h2 : y ≤ D)
    (h3 : D^2 - x^2 ≤ c*D^2+e*D) (h4 : D^2-y^2 ≤ c*D^2+e*D) :
    y ≤ 2*x+2*e ∧ |y-x| ≤ 2*c*x + 2*e := by
  have hd := FLRW.absorb_sup hx hc' he h3
  have h0 : c*D+e ≤ 2*c*x+2*e := by
    nlinarith [mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_right hc' he]
  have h5 := (drop_square hx h1 hc he h3).trans h0
  have h6 := (drop_square hy h2 hc he h4).trans h0
  exact ⟨h2.trans hd,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem on_compact (h : ContinuousOn f (Icc 0 T)) (ht : 0 ≤ T)
    (hf : ∀ x ∈ Icc 0 T, 0 ≤ f x) (hc : 0 ≤ c) (hc' : c ≤ 1/2) (he : 0 ≤ e)
    (hv : ∀ D ≥ (0:ℝ), (∀ x ∈ Icc 0 T, f x ≤ D) →
      ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |f y ^ 2 - f x ^ 2| ≤ c*D^2+e*D)
    (hy : y ∈ Icc 0 T) :
    f y ≤ 2*f 0+2*e ∧ |f y - f 0| ≤ 2*c*f 0+2*e := by
  have hz := left_mem_Icc.mpr ht
  obtain ⟨z,hz',hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ h
  have hD : ∀ x ∈ Icc 0 T, f x ≤ f z := fun _ hx => hm hx
  have he' := hv (f z) (hf z hz') hD
  exact max_compare (hf 0 hz) (hf y hy) hc hc' he (hD _ hz) (hD _ hy)
    ((le_abs_self _).trans (he' 0 hz z hz')) ((le_abs_self _).trans (he' _ hy z hz'))

end FLRW.Early
