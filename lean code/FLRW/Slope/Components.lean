import FLRW.Hardy.Endpoints

/-! Countable, disjoint bounded components of the nonzero set on a line. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace FLRW.Slope
variable {f : ℝ → ℝ} {x a b : ℝ}

def components (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < p.2 ∧ f p.1 = 0 ∧ f p.2 = 0 ∧ ∀ x ∈ Ioo p.1 p.2, f x ≠ 0}

lemma components_disjoint (f : ℝ → ℝ) :
    (components f).PairwiseDisjoint (fun p => Ioo p.1 p.2) := by
  intro p hp r hr hne
  rw [Function.onFun,Set.disjoint_left]
  intro x hx hy
  apply hne
  apply Prod.ext
  · rcases lt_trichotomy p.1 r.1 with h | h | h
    · exact (hp.2.2.2 _ ⟨h,hy.1.trans hx.2⟩ hr.2.1).elim
    · exact h
    exact (hr.2.2.2 _ ⟨h,hx.1.trans hy.2⟩ hp.2.1).elim
  rcases lt_trichotomy p.2 r.2 with h | h | h
  · exact (hr.2.2.2 _ ⟨hy.1.trans hx.2,h⟩ hp.2.2.1).elim
  · exact h
  exact (hp.2.2.2 _ ⟨hx.1.trans hy.2,h⟩ hr.2.2.1).elim

lemma components_countable (f : ℝ → ℝ) : (components f).Countable :=
  (components_disjoint f).countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun _ hp => nonempty_Ioo.mpr hp.1)

lemma covered (hf : Continuous f) (hx : f x ≠ 0)
    (ha : a ≤ x) (he : f a = 0) (hb : x ≤ b) (he' : f b = 0) :
    ∃ p ∈ components f, x ∈ Ioo p.1 p.2 := by
  let A := Iic x ∩ {t | f t = 0}
  let B := Ici x ∩ {t | f t = 0}
  have hc : IsClosed {t | f t = 0} := isClosed_eq hf continuous_const
  have hl : IsGreatest A (sSup A) :=
    (isClosed_Iic.inter hc).isGreatest_csSup ⟨a,ha,he⟩ ⟨x,fun _ h => h.1⟩
  have hu : IsLeast B (sInf B) :=
    (isClosed_Ici.inter hc).isLeast_csInf ⟨b,hb,he'⟩ ⟨x,fun _ h => h.1⟩
  have h1 : sSup A < x := lt_of_le_of_ne hl.1.1 fun e => hx (e ▸ hl.1.2)
  have h2 : x < sInf B := lt_of_le_of_ne hu.1.1 fun e => hx (e.symm ▸ hu.1.2)
  refine ⟨(sSup A,sInf B),⟨h1.trans h2,hl.1.2,hu.1.2,?_⟩,h1,h2⟩
  intro y hy hfy
  rcases le_total y x with h | h
  · exact hy.1.not_ge (hl.2 (show y ∈ A from ⟨h,hfy⟩))
  exact hy.2.not_ge (hu.2 (show y ∈ B from ⟨h,hfy⟩))

lemma mean {g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hab : (a,b) ∈ components f) : (∫ x in Ioo a b, g x) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hg.intervalIntegrable a b)]
  exact sub_eq_zero.mpr (hab.2.2.1.trans hab.2.1.symm)

end FLRW.Slope
