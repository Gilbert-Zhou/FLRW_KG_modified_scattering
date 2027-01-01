import FLRW.Critical.Geometric

noncomputable section
open Filter Set Real Topology
namespace FLRW
variable {q D : ℝ} {d : ℕ} {f : ℕ → CField d}

lemma exp_tail (hq : 0 < q) (D : ℝ) :
    Tendsto (fun y : ℝ => D * exp (-q*y)) atTop (𝓝 0) := by
  have ht := (tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hq)).mpr tendsto_id)).const_mul D
  rwa [mul_zero] at ht

lemma exp_tail_nat (hq : 0 < q) (D : ℝ) :
    Tendsto (fun n : ℕ => D * exp (-q*n)) atTop (𝓝 0) :=
  (exp_tail hq D).comp tendsto_natCast_atTop_atTop

lemma exp_limit (hq : 0 < q)
    (h : ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ‖f m-f n‖ ≤ D * exp (-q*n)) :
    ∃ w, Tendsto f atTop (𝓝 w) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and
    ((exp_tail_nat hq D).eventually (gt_mem_nhds hε)))
  refine ⟨N,?_⟩
  intro n hn m hm
  rcases le_total n m with hnm | hmn
  · rw [dist_comm,dist_eq_norm]
    exact ((hN n hn).1 m hnm).trans_lt (hN n hn).2
  · rw [dist_eq_norm]
    exact ((hN m hm).1 n hmn).trans_lt (hN m hm).2

lemma hBound_closed {X : Type*} {l : Filter X} [l.NeBot] {g : X → CField d}
    {u : CField d} {s r : ℝ} (h : Tendsto g l (𝓝 u))
    (H : ∀ᶠ x in l, HBound s r (g x) D) : HBound s r u D :=
  (isClosed_hBall s r D).mem_of_tendsto h H

end FLRW
