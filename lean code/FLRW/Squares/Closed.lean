import FLRW.Squares.Triangle

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}
variable {U V W : ℕ → CField d} {F : ℕ → ℕ → CField d} {X : Type*} {l : Filter X}

lemma bandTerm_limit {G : X → ℕ → CField d}
    (hc : ∀ j, 1 ≤ j → Tendsto (fun n => G n j) l (𝓝 (U j))) (i : ℕ) :
    Tendsto (fun n => bandTerm s r (G n) i) l (𝓝 (bandTerm s r U i)) :=
  ((hc (i+1) (Nat.succ_pos i)).norm.pow 2).const_mul _

lemma band_closed [l.NeBot] {G : X → ℕ → CField d}
    (hc : ∀ j, 1 ≤ j → Tendsto (fun n => G n j) l (𝓝 (U j)))
    (hm : ∀ᶠ n in l, BandFinite s r (G n) ∧ bandNorm s r (G n) ≤ C) :
    BandFinite s r U ∧ bandNorm s r U ≤ C := by
  have h := Squares.sum_closed (C:=C^2) (bandTerm_nonneg s r U) (bandTerm_limit hc)
    (hm.mono fun n hn => ⟨bandTerm_nonneg _ _ _,hn.1,by
      rw [← bandNorm_sq];exact pow_le_pow_left₀ (bandNorm_nonneg _ _ _) hn.2 2⟩)
  obtain ⟨n,hn⟩ := hm.exists
  exact ⟨h.1,Real.sqrt_le_iff.mpr ⟨(bandNorm_nonneg _ _ _).trans hn.2,h.2⟩⟩

lemma band_complete (h : ∀ n, BandFinite s r (F n))
    (hc : ∀ j, 1 ≤ j → Tendsto (fun n => F n j) atTop (𝓝 (U j)))
    (hd : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, bandNorm s r (F i-F j) < ε) :
    BandFinite s r U ∧ Tendsto (fun i => bandNorm s r (F i-U)) atTop (𝓝 0) := by
  have hh (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, BandFinite s r (F i-U) ∧ bandNorm s r (F i-U) ≤ ε := by
    obtain ⟨N,hN⟩ := hd ε hε
    filter_upwards [eventually_ge_atTop N] with i hi
    refine band_closed (G:=fun j => F i-F j) (fun j hj => tendsto_const_nhds.sub (hc j hj)) ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    exact ⟨(h i).sub (h j),(hN i hi j hj).le⟩
  obtain ⟨i,hi⟩ := (hh 1 zero_lt_one).exists
  have hu := (h i).sub hi.1
  rw [sub_sub_cancel] at hu
  refine ⟨hu,tendsto_order.mpr ⟨fun _ ha => .of_forall fun i =>
    ha.trans_le (bandNorm_nonneg _ _ _),?_⟩⟩
  intro ε hε
  filter_upwards [hh _ (half_pos hε)] with i hi
  exact hi.2.trans_lt (half_lt_self hε)

end FLRW
