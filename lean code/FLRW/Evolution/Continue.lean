import FLRW.Evolution.Extend

noncomputable section
open Set Filter Topology Real
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r R x y : ℝ} {u : CField d} {a : Amplitude d}

lemma point_trajectory (hs : M.Regular s) (hx : 0 ≤ x) (hu : InH s r u) :
    M.Trajectory s r (Icc x x) (fun _ => u) := by
  refine ⟨hs,fun _ ht => hx.trans ht.1,ordConnected_Icc,⟨fun _ _ => hu,?_⟩,?_⟩
  · intro t ht
    change Tendsto (fun _ => hNorm s r (u-u)) _ (𝓝 0)
    simp only [sub_self,hNorm_zero]
    exact tendsto_const_nhds
  · intro y z hy hz
    rw [le_antisymm hy.2 hy.1,le_antisymm hz.2 hz.1,intervalIntegral.integral_same,sub_self]

theorem continue_forward (hs : M.Regular s) (hβ : 1 ≤ M.β) (hu : InH s r u)
    (_hy : 0 ≤ y) (hr : 0 ≤ R)
    (h : ∀ x ∈ Icc (0:ℝ) y, ∀ a, M.Trajectory s r (Icc 0 x) a →
      a 0 = u → HBound s r (a x) R) :
    ∃ a, M.Trajectory s r (Icc 0 y) a ∧ a 0 = u := by
  obtain ⟨τ,hτ,he⟩ := M.extension hs hβ r hr
  have haux (n : ℕ) : ∃ x ≥ (0:ℝ), (y ≤ x ∨ (n:ℝ)*τ ≤ x) ∧
      ∃ a, M.Trajectory s r (Icc 0 x) a ∧ a 0 = u := by
    induction n with
    | zero => exact ⟨0,le_rfl,Or.inr (by simp),_,point_trajectory hs le_rfl hu,rfl⟩
    | succ n ih =>
      obtain ⟨x,hx,hx',a,ha,hi⟩ := ih
      by_cases hyx : y ≤ x
      · exact ⟨x,hx,Or.inl hyx,a,ha,hi⟩
      have h1 := hx'.resolve_left hyx
      obtain ⟨v,hv,hva,_⟩ := (he 0 x le_rfl hx a ha).1 (h x ⟨hx,le_of_not_ge hyx⟩ a ha hi)
      refine ⟨x+τ,by linarith,Or.inr ?_,v,hv,(hva (left_mem_Icc.mpr hx)).trans hi⟩
      rw [Nat.cast_succ]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (y/τ)
  obtain ⟨x,_,hx,a,ha,hi⟩ := haux n
  have hxy := hx.elim id (fun hx' => ((div_lt_iff₀ hτ).mp hn).le.trans hx')
  exact ⟨a,ha.mono (Icc_subset_Icc_right hxy) ordConnected_Icc,hi⟩

theorem continue_backward (hs : M.Regular s) (hβ : 1 ≤ M.β) (hu : InH s r u)
    (hy : 0 ≤ y) (hr : 0 ≤ R)
    (h : ∀ x ∈ Icc (0:ℝ) y, ∀ a, M.Trajectory s r (Icc x y) a →
      a y = u → HBound s r (a x) R) :
    ∃ a, M.Trajectory s r (Icc 0 y) a ∧ a y = u := by
  obtain ⟨τ,hτ,he⟩ := M.extension hs hβ r hr
  have haux (n : ℕ) : ∃ x ∈ Icc (0:ℝ) y, x ≤ max 0 (y-(n:ℝ)*τ) ∧
      ∃ a, M.Trajectory s r (Icc x y) a ∧ a y = u := by
    induction n with
    | zero => exact ⟨y,⟨hy,le_rfl⟩,by simp,_,point_trajectory hs hy hu,rfl⟩
    | succ n ih =>
      obtain ⟨x,hx,hx',a,ha,hi⟩ := ih
      obtain ⟨v,hv,hva,_⟩ := (he x y hx.1 hx.2 a ha).2 (h x hx a ha hi)
      refine ⟨max 0 (x-τ),⟨le_max_left _ _,max_le hy ((sub_le_self _ hτ.le).trans hx.2)⟩,
        max_le (le_max_left _ _) ?_,v,hv,(hva (right_mem_Icc.mpr hx.2)).trans hi⟩
      rw [Nat.cast_succ]
      rcases le_max_iff.mp hx' with hh | hh
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (y/τ)
  obtain ⟨x,hx,hx',a,ha,hi⟩ := haux n
  rw [max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ hτ).mp hn).le)] at hx'
  rw [le_antisymm hx' hx.1] at ha
  exact ⟨a,ha,hi⟩

end FLRW.Model
