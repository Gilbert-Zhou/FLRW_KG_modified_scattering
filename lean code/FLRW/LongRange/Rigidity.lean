import FLRW.LongRange.Lower

/-! The two powers at infinity are incompatible for a nonzero solution. -/
noncomputable section
open Set Real Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {u w : Path d}

theorem EnergySolution.zero_of_decay (hu : M.EnergySolution u) (hp : M.p ≤ M.pc)
    (h : M.EnergyIdentity u) (hz : Tendsto (fun t => dataNorm (1/2) (u t)) atTop (𝓝 0)) :
    EqOn u 0 forwardTime := by
  obtain ⟨G,he⟩ := energyIdentity_iff.mp h
  by_contra hn
  obtain ⟨C,hC,hl⟩ := he.second_lower hp hz (he.late_positive hp hu hz hn)
  obtain ⟨B,_,hb⟩ := he.upper hp hz
  have hz' := (timePower_decay (half_pos M.β_pos)).const_mul B
  rw [mul_zero] at hz'
  obtain ⟨t,⟨⟨hlt,hbt⟩,ht⟩,hct⟩ :=
    (((hl.and hb).and (eventually_ge_atTop (0:ℝ))).and (hz'.eventually (gt_mem_nhds hC))).exists
  have hx := hlt.trans hbt
  rw [show -M.β = -(M.β/2) + -(M.β/2) by ring, rpow_add (T_pos ht), ← mul_assoc] at hx
  exact (not_lt.mpr (le_of_mul_le_mul_right hx (rpow_pos_of_pos (T_pos ht) _))) hct

theorem EnergySolution.zero_of_strong_zero (hu : M.EnergySolution u) (hp : M.p ≤ M.pc)
    (h : M.EnergyIdentity u) (hc : StrongCompares u w) (hw : EqOn w 0 forwardTime) :
    EqOn u 0 forwardTime := by
  apply hu.zero_of_decay hp h
  refine Tendsto.congr' ?_ hc
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [hw (show t ∈ forwardTime from ht)]

end FLRW.Model
