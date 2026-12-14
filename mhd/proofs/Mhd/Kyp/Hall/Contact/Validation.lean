import Mhd.Kyp.Hall.Contact.Data

/-! Kernel replay over all entries of the common interval matrix. -/

namespace Mhd.HallContrast.Continuation

set_option maxRecDepth 10000 in
theorem defect_check : ∀ i j, (defectBound i j).small 20 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem center_check : ∀ i, (rowBound i endpointBox centerBox).small 2000 = true := by
  decide +kernel

end Mhd.HallContrast.Continuation
