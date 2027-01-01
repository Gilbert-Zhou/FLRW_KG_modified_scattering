import FLRW.Scattering
import FLRW.EdS.Reduction

/-! Theorem 1.1, including the gradient limit. -/
namespace FLRW

theorem edsScattering : EdSStatement := eds_of_scattering scattering

end FLRW
