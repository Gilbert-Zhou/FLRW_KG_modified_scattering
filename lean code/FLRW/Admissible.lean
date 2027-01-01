import FLRW.ParameterFacts

/-! Strict margins in (5.1). ζ and η are fixed before b is decreased. -/
noncomputable section
open Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {s : ℝ}

theorem Regular.one_lt (hs : M.Regular s) : 1 < s := by linarith [hs.1,M.d_ge]
theorem Regular.pos (hs : M.Regular s) : 0 < s := by linarith [hs.one_lt M]

theorem suborder_regular {b : ℝ} (hs : M.Regular s) (hb : Suborder d s b) :
    M.Regular b := ⟨hb.1, hb.2.trans hs.2⟩

theorem exists_rate {b : ℝ} (hs : M.Regular s) (hb : Suborder d s b) :
    ∃ η, M.Rate s b η :=
  exists_between (div_pos (M.ρ_pos (hs.pos M) hb.2) (by norm_num : (0:ℝ) < 10))

theorem exists_band_parameters (hs : M.Regular s) :
    ∃ b s' γ ζ η : ℝ, b < s ∧ (d : ℝ) / 2 < b ∧
      ∀ b₁ ∈ Ioo b s, M.BandParameters s b₁ b s' γ ζ η := by
  obtain ⟨s', hs', hs''⟩ := exists_between hs.2
  obtain ⟨γ, hγ, hγs⟩ := exists_between
    (mul_pos M.θ_pos (lt_min zero_lt_one (sub_pos.mpr hs.1)))
  have hsg := add_pos (hs.pos M) hγ
  obtain ⟨ζ,hζ,hζ'⟩ := exists_between (lt_min zero_lt_one (div_pos hγ hsg))
  have hz := (lt_min_iff.mp hζ').1
  have hz' := (lt_div_iff₀ hsg).mp (lt_min_iff.mp hζ').2
  let f := fun x : ℝ => (1-ζ)*x + ζ*s'
  let g := fun x : ℝ => (1-ζ)*(x+γ)
  have hf : s < f s := by
    unfold f; nlinarith [mul_pos hζ (sub_pos.mpr hs')]
  have hg : s < g s := by unfold g; linarith
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min
    (show (0:ℝ) < 1/4 by norm_num)
    (lt_min (div_pos (sub_pos.mpr hf) (by norm_num : (0:ℝ) < 4))
            (div_pos (sub_pos.mpr hg) (by norm_num : (0:ℝ) < 4))))
  obtain ⟨hη₁,hη₂,hη₃⟩ : η < 1/4 ∧ η < (f s - s)/4 ∧ η < (g s - s)/4 := by
    simpa only [lt_min_iff] using hη'
  have hlim : Tendsto (fun x : ℝ => x) (𝓝[<] s) (𝓝 s) := nhdsWithin_le_nhds
  have hlim₁ : Tendsto f (𝓝[<] s) (𝓝 (f s)) :=
    (tendsto_const_nhds.mul hlim).add tendsto_const_nhds
  have hlim₂ : Tendsto g (𝓝[<] s) (𝓝 (g s)) :=
    tendsto_const_nhds.mul (hlim.add tendsto_const_nhds)
  have hlim₃ : Tendsto (fun x : ℝ => M.θ * min 1 (x - d / 2)) (𝓝[<] s)
      (𝓝 (M.θ * min 1 (s - d / 2))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.min (hlim.sub tendsto_const_nhds))
  have he : ∀ᶠ b : ℝ in 𝓝[<] s, b < s ∧ (d:ℝ)/2 < b ∧
      γ < M.θ * min 1 (b - d / 2) ∧ s + 4*η < f b ∧ s + 4*η < g b :=
    (show ∀ᶠ b : ℝ in 𝓝[<] s, b < s from self_mem_nhdsWithin).and
      ((hlim.eventually_const_lt hs.1).and ((hlim₃.eventually_const_lt hγs).and
        ((hlim₁.eventually_const_lt (by linarith : s + 4*η < f s)).and
          (hlim₂.eventually_const_lt (by linarith : s + 4*η < g s)))))
  obtain ⟨b,hbs,hdb,hγb,hfb,hgb⟩ := he.exists
  exact ⟨b,s',γ,ζ,η,hbs,hdb,fun b₁ hb₁ =>
    ⟨hs',hs'',hdb,hb₁.1,hb₁.2,hγ,hγb,hζ,hz,hη,hη₁,hfb,hgb⟩⟩

theorem exists_allowed (hs : M.Regular s) : ∃ b₁, M.Allowed s b₁ := by
  obtain ⟨b,s',γ,ζ,η,hbs,_,h⟩ := M.exists_band_parameters hs
  obtain ⟨b₁,hb₁⟩ := exists_between hbs
  exact ⟨b₁,b,s',γ,ζ,η,h b₁ hb₁⟩

theorem Allowed.suborder {M : Model d} {b₁ : ℝ} (h : M.Allowed s b₁) : Suborder d s b₁ := by
  obtain ⟨_,_,_,_,_,_,_,hd,hb,hb',_⟩ := h
  exact ⟨hd.trans hb,hb'⟩

end FLRW.Model
