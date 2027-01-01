import FLRW.ScatteringDefinitions

noncomputable section
open Set
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b η : ℝ} {F : Data d → Path d} {U V : Set (Data d)}

lemma WellPosed.mono (hf : M.WellPosed s U F) (hV : V ⊆ U) : M.WellPosed s V F := by
  refine ⟨⟨hV.trans hf.1.1,fun _ hv => hf.1.2.1 _ (hV hv),?_⟩,
    fun _ hv => hf.2 _ (hV hv)⟩
  intro x hx R hR ε hε
  obtain ⟨δ,hδ,he⟩ := hf.1.2.2 _ (hV hx) R hR ε hε
  exact ⟨δ,hδ,fun _ hy => he _ (hV hy)⟩

theorem ShortRange.smallGlobal (h : M.ShortRange s) : M.SmallGlobal s := by
  obtain ⟨U,V,S,W,F,C,_,⟨_,_,ε,hε,hU⟩,_,_,hf,_⟩ := h
  exact ⟨ε/2,half_pos hε,F,hf.mono fun _ hx => hU
    ⟨hx.1,hx.2.trans_lt (half_lt_self hε)⟩⟩

theorem CriticalPhysical.smallGlobal (h : M.CriticalPhysical s b η) : M.SmallGlobal s := by
  obtain ⟨ε,C,hε,_,F,S,hf,_⟩ := h
  exact ⟨ε,hε,F,hf⟩

end FLRW.Model
