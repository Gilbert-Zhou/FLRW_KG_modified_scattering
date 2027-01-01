import FLRW.Analysis.Representation
import FLRW.Embedding

/-! Finite Lebesgue exponents on L² classes. All norm bounds include membership. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
  {f g : Lp E 2 (volume : Measure (Space d))} {q C D : ℝ}

def QBound (q : ℝ) (f : Lp E 2 (volume : Measure (Space d))) (C : ℝ) : Prop :=
  MemLp f (ENNReal.ofReal q) volume ∧ lpNorm f (ENNReal.ofReal q) volume ≤ C

theorem QBound.nonneg (h : QBound q f C) : 0 ≤ C := lpNorm_nonneg.trans h.2

theorem QBound.mono (h : QBound q f C) (h' : C ≤ D) : QBound q f D :=
  ⟨h.1,h.2.trans h'⟩

theorem QBound.add (hf : QBound q f C) (hg : QBound q g D) (hq : 1 ≤ q) :
    QBound q (f+g) (C+D) := by
  have he := Lp.coeFn_add f g
  refine ⟨by rw [memLp_iff,eLpNorm_congr_ae he]; exact MemLp.add hf.1 hg.1,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae he,toReal_eLpNorm]
  exact (lpNorm_add_le hf.1 (by simpa using ENNReal.ofReal_le_ofReal hq)).trans
    (add_le_add hf.2 hg.2)

theorem QBound.of_limit {v : ℕ → Lp E 2 (volume : Measure (Space d))}
    (h : Tendsto v atTop (𝓝 f)) (hb : ∀ n, QBound q (v n) C) : QBound q f C := by
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hc := (hb 0).nonneg
  have he : eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C := by
    apply Lp.eLpNorm_le_of_ae_tendsto (f := fun n => (v (k n) : Space d → E)) _
      (fun _ => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hk
    filter_upwards with n
    exact (ENNReal.le_ofReal_iff_toReal_le (hb (k n)).1.ne hc).mpr (hb _).2
  have hm := he.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hm,(ENNReal.le_ofReal_iff_toReal_le hm.ne hc).mp he⟩

theorem memLp_real_iff (hq : 0 < q) :
    MemLp f (ENNReal.ofReal q) volume ↔ Integrable (fun x => ‖f x‖ ^ q) := by
  have h0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [← memLp_norm_rpow_iff (Lp.aestronglyMeasurable f) h0 ENNReal.ofReal_ne_top,
    ENNReal.div_self h0 ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hq.le,
    memLp_one_iff_integrable]

theorem lpNorm_power (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) volume) :
    lpNorm f (ENNReal.ofReal q) volume ^ q = ∫ x, ‖f x‖ ^ q := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable,ENNReal.toReal_ofReal hq.le,
    ← rpow_mul (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hq.ne',rpow_one]

theorem QBound.integral (h : QBound q f C) (hq : 0 < q) :
    Integrable (fun x => ‖f x‖ ^ q) ∧ (∫ x, ‖f x‖ ^ q) ≤ C ^ q :=
  ⟨(memLp_real_iff hq).mp h.1, by
    rw [← lpNorm_power hq h.1]
    exact rpow_le_rpow lpNorm_nonneg h.2 hq.le⟩

theorem QBound.of_integral (hq : 0 < q) (hc : 0 ≤ C)
    (hi : Integrable (fun x => ‖f x‖ ^ q)) (h : (∫ x, ‖f x‖ ^ q) ≤ C ^ q) :
    QBound q f C := by
  have hm := (memLp_real_iff hq).mpr hi
  exact ⟨hm,(rpow_le_rpow_iff lpNorm_nonneg hc hq).mp ((lpNorm_power hq hm).trans_le h)⟩

theorem QBound.real {u : RField d} (h : QBound q (complexify u) C) : QBound q u C := by
  have e : eLpNorm u (ENNReal.ofReal q) volume = eLpNorm (complexify u) (ENNReal.ofReal q) volume := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [complexify_ae u] with x hx
    simp [hx]
  rw [QBound,memLp_iff,← toReal_eLpNorm,e]
  exact h

end FLRW
