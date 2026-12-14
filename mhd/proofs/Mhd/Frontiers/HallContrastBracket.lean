import Mhd.Frontiers.HallContrastBlocks

/-! An exact contrast bracket. The upper certificate is independent of
the algebraic contact computation and of any floating-point SDP solve. -/

namespace Mhd.HallContrast
noncomputable section

def lo : ℝ := 525631510418397 / 10^15
def hi : ℝ := 525631510418398 / 10^15

theorem lower_witness : ∃ p, Strict p lo 0 := by
  refine ⟨⟨2576096735162387403 / 10^19, -842030136102695523 / 2500000000000000000,
    5081144997441037601 / 10^19, 42846356947210293 / 125000000000000000⟩, ?_⟩
  norm_num [Strict, Block.Strict, left, right, Block.penalize, ratio, lo]

/-- Two nearby directions at the fast right block
close the rational separating combination at this precision. -/
theorem upper_exclusion : ¬ ∃ p, Weak p hi 0 := by
  rintro ⟨p,h⟩
  have a := h.1 1 (-33887771469/100000000000)
  have b := h.2.1 1 (-5584758023/15625000000)
  have d := h.2.2.1 1 (6373275748183/1000000000000)
  have e := h.2.2.2 1 (2977961675721/500000000000)
  have f := h.2.2.2 1 (2977961676721/500000000000)
  norm_num [left, right, Block.eval, Block.penalize, ratio, hi] at a b d e f
  linarith only [a,b,d,e,f]

end
end Mhd.HallContrast
