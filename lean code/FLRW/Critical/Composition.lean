import FLRW.Critical.Maps

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {U : Set (CField d)} {F B : CField d → Amplitude d} {S : CField d → CField d}
variable {E} {c η' K' ε' : ℝ} {E' : M.CriticalEstimates b c η'}
  {F' B' : CField d → Amplitude d} {S' : CField d → CField d}

lemma compose_direct (g : E.Reverse K ε B) (h' : E'.Direct K' ε' F' S')
    (hu : u ∈ input d s ε) (hv : B u 0 ∈ input d b ε') :
    S' (B u 0) = u := by
  have ha := (g.atInput u hu).traj
  have hf := h'.atInput _ hv
  have he := hf.1.path.traj.unique ha E.beta (show (0:ℝ) ≤ 0 from le_rfl) hf.2
  have hp := (g.pair hu).profile E.sub E.rate
  have hp' := (h'.pair hv).profile E'.sub E'.rate
  apply hp'.unique
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  rw [he hy]

lemma slower (E : M.CriticalEstimates s b η) : M.ρ b 0 / 2 ≤ M.ρ s 0 - 3*η := by
  refine le_trans ?_ (E.rate.half E.sub).2
  simp only [ρ,zero_div,sub_zero,mul_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_min E.sub.2.le le_rfl) M.ν_pos.le) (by norm_num)

def SameProfileUnique (M : Model d) (b L : ℝ) : Prop :=
  ∀ W : CField d, ∀ u v : Path d, ∀ a f : Amplitude d,
    M.BackwardClass (M.ρ b 0/2) L W u a → M.BackwardClass (M.ρ b 0/2) L W v f →
      EqOn a f forwardTime ∧ EqOn u v forwardTime

lemma compose_reverse (h : E.Direct K ε F S) (g' : E'.Reverse K' ε' B')
    (hu : u ∈ input d s ε) (hv : S u ∈ input d b ε')
    (hL : SameProfileUnique M b L) (h1 : E.pairCost K * hNorm s 0 u ≤ L)
    (h2 : E'.pairCost K' * hNorm b 0 (S u) ≤ L) :
    B' (S u) 0 = u := by
  have hf := h.atInput _ hu
  have hg := g'.atInput _ hv
  have h3 := (h.pair hu).backwardClass E.sub E.slower (E.regular.half M).le
    hf.1.path.traj.recover.1 h1
  have h4 := (g'.pair hv).backwardClass E'.sub (E'.rate.half E'.sub).2 (E'.regular_b.half M).le
    hg.traj.recover.1 h2
  exact ((hL _ _ _ _ _ h4 h3).1 (show (0:ℝ) ≤ 0 from le_rfl)).trans hf.2

lemma common_radius (h : E.Sizing K ε) (h' : E'.Sizing K' ε') (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ E.endCost*δ ≤ ε' ∧ E.pairCost K*δ ≤ L ∧
      E'.pairCost K'*(E.endCost*δ) ≤ L := by
  have h1 := E.end_pos
  have h2 := E.pair_pos h.one
  have h3 := E'.pair_pos h'.one
  let δ := min ε (min (ε'/E.endCost) (min (L/E.pairCost K)
    (L/(E'.pairCost K'*E.endCost))))
  have hp := h.pos
  have hp' := h'.pos
  have ha : δ ≤ ε'/E.endCost := (min_le_right _ _).trans (min_le_left _ _)
  have hb : δ ≤ min (L/E.pairCost K) (L/(E'.pairCost K'*E.endCost)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,by unfold δ; positivity,min_le_left _ _,(le_div_iff₀' h1).mp ha,
    (le_div_iff₀' h2).mp (hb.trans (min_le_left _ _)),?_⟩
  rw [← mul_assoc]
  exact (le_div_iff₀' (mul_pos h3 h1)).mp (hb.trans (min_le_right _ _))

end CriticalEstimates
end FLRW.Model
