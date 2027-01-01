import FLRW.Composition.Rotation

/-! Strict gaps for the scale-dependent rotation. The input band exponent
is chosen first, including at the integer order s = 2. -/
noncomputable section
open Real Filter Set Topology
namespace FLRW.Model
open Taylor
variable {d : ℕ} (M : Model d) {D s b S γ : ℝ}

structure ScaleGap (D s b S γ : ℝ) : Prop where
  sub : Suborder d s b
  above : s < S
  order : M.CompOrder S
  indices : Taylor.Orders S γ
  below : γ < M.k
  strict0 : strictOrder d S 0 < b
  strict1 : strictOrder d S (S-(1+γ)) < b
  first : D*(S-b) < S-1
  second : D*(S-b) < S/2

lemma scale_gap (hs : M.Regular s) (hD : 0 < D) :
    ∃ b S γ, M.ScaleGap D s b S γ := by
  obtain ⟨γ,ho,hk⟩ := (hs.comp M).orders M
  have h1 := hs.one_lt M
  have h2 := hs.1
  have h3 := hs.2
  have hg := ho.pos
  have h4 := ho.gap
  have h5 : 0 < (s-(d:ℝ)/2)*γ := mul_pos (sub_pos.mpr h2) hg
  let a := min (s-(d:ℝ)/2) (min (5/2) (M.p+1/2) - s)
  let e := min (1/2-(s-(1+γ))) (((s-(d:ℝ)/2)*γ)/(2+γ))
  let f := min ((s-1)/(2*D)) (s/(4*D))
  have ha : 0 < a := lt_min (sub_pos.mpr h2) (sub_pos.mpr h3)
  have he : 0 < e := lt_min (sub_pos.mpr h4) (by positivity)
  have hf : 0 < f := lt_min (div_pos (by linarith) (by positivity))
    (div_pos (by linarith) (by positivity))
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min ha (lt_min he hf))
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp (lt_min_iff.mp ht').1
  obtain ⟨ht3,ht4⟩ := lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp ht').2).1
  obtain ⟨ht5,ht6⟩ := lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp ht').2).2
  rw [lt_div_iff₀ (by positivity : 0 < 2+γ)] at ht4
  rw [lt_div_iff₀ (by positivity : 0 < 2*D)] at ht5
  rw [lt_div_iff₀ (by positivity : 0 < 4*D)] at ht6
  have hl := ho.lower
  have hB : (d:ℝ)/2 < s-t := by linarith
  have hU : s+t < min (5/2) (M.p+1/2) := by linarith
  have hp : s+t-(d:ℝ)/2 < (s-t-(d:ℝ)/2) * (1+γ) := by linarith
  refine ⟨s-t,s+t,γ,⟨hB,by linarith⟩,by linarith,⟨by linarith,hU⟩,
    ⟨by linarith,by linarith [(lt_min_iff.mp hU).1],by linarith,hg,ho.small⟩,hk,?_,?_,
    by linarith,by linarith⟩
  · rw [strictOrder,sub_zero,← lt_sub_iff_add_lt',div_lt_iff₀ (by linarith : 0 < s+t)]
    exact hp.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  · rw [strictOrder,sub_sub_cancel,← lt_sub_iff_add_lt',
      div_lt_iff₀ (by positivity : 0 < 1+γ)]
    exact hp

end FLRW.Model
