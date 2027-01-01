import FLRW.Short.Neighborhood

/-! The complete short-range clause of Theorem 1.3 in the original variables. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s C R : ℝ}

lemma fade_ell {t : ℝ} (M : Model d) (ht : 0 ≤ t) :
    M.fade (ell t) = T t ^ (1-M.β) := by
  rw [Real.rpow_def_of_pos (T_pos ht),fade,ell,mul_comm]

lemma short_scale {t : ℝ} (hβ : 1 < M.β) (hc : 0 < C)
    (ht : 0 ≤ t) {δ X : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ X) (hb : X ≤ M.traceConst*δ) :
    √M.energyBound * (M.shortConst C * X ^ M.p * M.fade (ell t)) ≤
      √M.energyBound*M.shortConst C*M.traceConst^M.p * δ^M.p * T t ^ (1-M.β) := by
  have h1 := Real.rpow_le_rpow hx hb M.p_pos.le
  have h2 := mul_le_mul_of_nonneg_left h1 (shortConst_pos hc hβ).le
  have h3 := mul_le_mul_of_nonneg_right h2 (M.fade_pos (ell t)).le
  refine (mul_le_mul_of_nonneg_left h3 (sqrt_nonneg _)).trans_eq ?_
  rw [Real.mul_rpow M.traceConst_pos.le hδ,fade_ell M ht]
  ring

theorem Window.short_range (h : M.Window s 0 C R forwardTime) (hr : 0 < R) (hβ : 1 < M.β) :
    M.ShortRange s := by
  let A : Data d → Amplitude d := fun D => M.shortPath s 0 R (Iic 0) (M.initialAmp D)
  let U := M.shortDomain s R (Iic 0) univ
  have hu := h.short_neighborhood hr (Iic 0) univ
  have hs := h.ctl.regular
  have ha (D : Data d) (hd : D ∈ U) : M.Fixed s 0 R forwardTime (Iic 0) (M.initialAmp D) (A D) :=
    h.short hd.1.2 _
  have hw := wellPosed_of_trajectories (A := A) hs hβ.le hu.2.1
    (fun D hd => (ha D hd).traj h hd.1.2.1 ordConnected_Ici) (fun D hd => (ha D hd).initial)
  have hp := M.energyBound_pos
  have hq := shortConst_pos h.ctl.pos hβ
  have hz := M.traceConst_pos
  refine ⟨U,M.shortDomain s R univ (Iic 0),M.shortData s R (Iic 0) univ,
    M.shortData s R univ (Iic 0),fun D => M.recoverPath (A D),
    √M.energyBound*M.shortConst C*M.traceConst^M.p,by positivity,
    hu,h.short_neighborhood hr univ (Iic 0),h.short_homeo (Iic 0) univ,hw,?_⟩
  intro D hd
  let W := M.shortMap s 0 R (Iic 0) univ (M.initialAmp D)
  obtain ⟨hl,hl',he,hc,huni,hact⟩ := h.comparison hβ (ha D hd) hd.1.2 (v := W) rfl
  refine ⟨M.shortLinear W,hl,hl',he,hc,huni,?_⟩
  intro t ht
  have hh := hact t ht
  refine ⟨hh.1,hh.2.trans ?_⟩
  exact short_scale hβ h.ctl.pos ht (dataNorm_nonneg _ _) (hNorm_nonneg _ _ _)
    (M.initialAmp_bound (hs.half M).le hd.1.1).2

theorem shortRange (hs : M.Regular s) (hp : M.pc < M.p) : M.ShortRange s := by
  obtain ⟨C,hc⟩ := M.rhs_control hs 0
  have hβ := M.one_lt_β_iff.mpr hp
  obtain ⟨R,hR,h⟩ := hc.short_window hβ
  exact h.short_range hR hβ

end FLRW.Model
