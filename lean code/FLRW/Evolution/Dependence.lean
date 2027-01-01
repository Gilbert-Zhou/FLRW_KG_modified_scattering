import FLRW.Evolution.ShortDependence

/-! Finite continuation of continuous dependence from either endpoint or an
interior trace. The bound used to choose the step concerns only the limit path. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model.Trajectory
variable {d : ℕ} {M : Model d} {s r C R x l b τ : ℝ} {v : Amplitude d}
  {X : Type*} {L : Filter X} [L.IsCountablyGenerated] {A : X → Amplitude d}

private theorem propagate (hβ : 1 ≤ M.β) (hτ : 0 < τ)
    (hw : ∀ l b, 0 ≤ l → l ≤ b → b-l ≤ τ → M.Window s r C R (Icc l b))
    (n : ℕ) (hl : 0 ≤ l) (hx : x ∈ Icc l b) (hlen : b-l ≤ n*τ)
    (hv : M.Trajectory s r (Icc l b) v) (hB : ∀ t ∈ Icc l b, hNorm s r (v t) < R/2)
    (ha : ∀ᶠ j in L, M.Trajectory s r (Icc l b) (A j))
    (ht : HTendsto s r (fun j => A j x) L (v x)) :
    ConvergesOn s r (Icc l b) A L v := by
  induction n generalizing l b x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hlen
    have h := hw l b hl (hx.1.trans hx.2) (hlen.trans hτ.le)
    exact h.depend hβ hx hv (fun t hy => ⟨hv.mem hy,by linarith [hB t hy,h.rad]⟩)
      (hB _ hx) ha ht
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hlen
    let m := min b (l+τ)
    have hm : m ≤ b := min_le_left _ _
    have hm' : l ≤ m := le_min (hx.1.trans hx.2) (le_add_of_nonneg_right hτ.le)
    have h1 : m-l ≤ τ := by linarith [show m ≤ l+τ from min_le_right _ _]
    have h2 : b-m ≤ n*τ := by
      apply sub_le_iff_le_add.mpr
      rw [show m = min b (l+τ) by rfl,add_min]
      exact le_min (le_add_of_nonneg_left (by positivity)) (by linarith)
    have il : Icc l m ⊆ Icc l b := Icc_subset_Icc le_rfl hm
    have ir : Icc m b ⊆ Icc l b := Icc_subset_Icc hm' le_rfl
    have vl := hv.mono il ordConnected_Icc
    have vr := hv.mono ir ordConnected_Icc
    have al := ha.mono (fun _ hn => hn.mono il ordConnected_Icc)
    have ar := ha.mono (fun _ hn => hn.mono ir ordConnected_Icc)
    have w := hw l m hl hm' h1
    have hL : ∀ t ∈ Icc l m, HBound s r (v t) R :=
      fun t hy => ⟨vl.mem hy,by linarith [hB t (il hy),w.rad]⟩
    have ml : m ∈ Icc l m := ⟨hm',le_rfl⟩
    have mr : m ∈ Icc m b := ⟨le_rfl,hm⟩
    rcases le_total x m with hxm | hmx
    · have h := w.depend hβ (show x ∈ Icc l m from ⟨hx.1,hxm⟩) vl hL (hB _ hx) al ht
      exact h.join (ih (hl.trans hm') mr h2 vr (fun _ hy => hB _ (ir hy)) ar
        (h.atPoint vl al ml))
    · have h := ih (hl.trans hm') (show x ∈ Icc m b from ⟨hmx,hx.2⟩)
        h2 vr (fun _ hy => hB _ (ir hy)) ar ht
      exact (w.depend hβ ml vl hL (hB _ (il ml)) al (h.atPoint vr ar mr)).join h

theorem dependence (hv : M.Trajectory s r (Icc l b) v) (hβ : 1 ≤ M.β)
    (hx : x ∈ Icc l b) (ha : ∀ᶠ j in L, M.Trajectory s r (Icc l b) (A j))
    (ht : HTendsto s r (fun j => A j x) L (v x)) : ConvergesOn s r (Icc l b) A L v := by
  obtain ⟨K,hk,hK⟩ := hv.bounded isCompact_Icc Subset.rfl
  obtain ⟨C,hc⟩ := M.rhs_control hv.regular r
  obtain ⟨τ,hτ,hw⟩ := hc.local_window hβ (show 0 ≤ 2*(K+1) by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-l)/τ)
  have hl := hv.sub (left_mem_Icc.mpr (hx.1.trans hx.2))
  exact propagate hβ hτ hw n hl hx ((div_lt_iff₀ hτ).mp hn).le hv
    (fun t hy => by linarith [(hK t hy).2]) ha ht

end FLRW.Model.Trajectory
