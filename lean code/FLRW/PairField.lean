import FLRW.Quadratic

/-! The signed real coordinates of a complex amplitude and the spectra of real pairs. -/
noncomputable section
open MeasureTheory Complex
namespace FLRW
variable {d : ℕ}

abbrev CPlane := ℂ × ℂ

def freqPair (u : Data d) (ξ : Space d) : CPlane :=
  (FT (complexify u.1) ξ,FT (complexify u.2) ξ)

def unpack (w : CField d) : Data d := (realPart w,-imagPart w)
def pack (u : Data d) : CField d := complexify u.1 - I • complexify u.2

def ampPair (w : CField d) : Space d → CPlane := freqPair (unpack w)

def quad (z : CPlane) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

theorem quad_nonneg (z : CPlane) : 0 ≤ quad z := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem sq_fst_le_quad (z : CPlane) : ‖z.1‖ ^ 2 ≤ quad z :=
  le_add_of_nonneg_right (sq_nonneg _)
theorem sq_snd_le_quad (z : CPlane) : ‖z.2‖ ^ 2 ≤ quad z :=
  le_add_of_nonneg_left (sq_nonneg _)

theorem freqPair_meas (u : Data d) : AEStronglyMeasurable (freqPair u) volume :=
  (Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)

theorem freqPair_ext {u v : Data d} (h : freqPair u =ᵐ[volume] freqPair v) : u = v := by
  have he : Function.Injective (complexify (d := d)) :=
    Function.LeftInverse.injective realPart_complexify
  apply Prod.ext
  · exact he (FT.injective (Lp.ext (h.mono fun _ hx => congrArg Prod.fst hx)))
  · exact he (FT.injective (Lp.ext (h.mono fun _ hx => congrArg Prod.snd hx)))

theorem pack_ae (u : Data d) :
    ∀ᵐ x ∂volume, pack u x = (u.1 x : ℂ) - I * (u.2 x : ℂ) := by
  filter_upwards [complexify_ae u.1,complexify_ae u.2,Lp.coeFn_smul I (complexify u.2),
    Lp.coeFn_sub (complexify u.1) (I • complexify u.2)] with x h1 h2 h3 h4
  simp only [pack,h4,Pi.sub_apply,h3,Pi.smul_apply,h1,h2,smul_eq_mul]

theorem FT_pack_ae (u : Data d) :
    ∀ᵐ ξ ∂volume, FT (pack u) ξ = (freqPair u ξ).1 - I * (freqPair u ξ).2 := by
  filter_upwards [Lp.coeFn_smul I (FT (complexify u.2)),
    Lp.coeFn_sub (FT (complexify u.1)) (I • FT (complexify u.2))] with ξ h1 h2
  simp only [pack,freqPair,map_sub,map_smul,h2,Pi.sub_apply,h1,Pi.smul_apply,smul_eq_mul]

@[simp] theorem unpack_pack (u : Data d) : unpack (pack u) = u := by
  apply Prod.ext <;> apply Lp.ext
  · filter_upwards [realPart_ae (pack u),pack_ae u] with x h1 h2
    simp [unpack,h1,h2]
  · filter_upwards [imagPart_ae (pack u),pack_ae u,Lp.coeFn_neg (imagPart (pack u))]
      with x h1 h2 h3
    simp only [unpack,h3,Pi.neg_apply,h1,h2]
    simp

@[simp] theorem pack_unpack (w : CField d) : pack (unpack w) = w := by
  apply Lp.ext
  filter_upwards [pack_ae (unpack w),realPart_ae w,imagPart_ae w,Lp.coeFn_neg (imagPart w)]
    with x hp hr hi hn
  rw [hp]
  simp only [unpack,hn,Pi.neg_apply,hr,hi]
  apply Complex.ext <;> simp

theorem unpack_add (a b : CField d) : unpack (a+b) = unpack a + unpack b := by
  simp [unpack,Prod.mk_add_mk]
  exact add_comm _ _

theorem unpack_smul (r : ℝ) (a : CField d) : unpack (r • a) = r • unpack a := by
  simp [unpack,Prod.smul_mk]

theorem signed_parallelogram (z : CPlane) :
    2 * quad z = ‖z.1 - I * z.2‖ ^ 2 + ‖z.1 + I * z.2‖ ^ 2 := by
  rw [add_comm,parallelogram_law_with_norm ℂ,norm_mul,norm_I,one_mul]
  rfl

end FLRW
