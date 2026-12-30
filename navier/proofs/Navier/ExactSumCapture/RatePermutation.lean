import Navier.ExactSumCapture.RateSum

/-! Independence of stage order and scratch, down to the sign bit of zero. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open kulisch (Rate)
open Report (Scratch)
open Navier.ExactRoundCapture (Correct)
open Navier.SourceProofs.Word (exponent)

namespace Stage

/-- An empty reduction gives positive zero. In all other cases only
the terms selected by nonzero weights can affect the zero sign. -/
theorem zeroSign_iff (x y z : Rate) :
    zeroSign x y z = true ↔
      (∃ t ∈ [x, y, z], t.weight ≠ 0#u32) ∧
      (∀ t ∈ [x, y, z], unusedOrNegativeZero t = true) := by
  simp [zeroSign, and_assoc, or_assoc]

theorem identical {x y z u v w : Rate} (p : [x, y, z].Perm [u, v, w]) :
    total x y z = total u v w ∧ totalSign x y z = totalSign u v w := by
  have eq : total x y z = total u v w := by
    simpa [total, add_assoc] using (p.map weighted).sum_eq
  have same : zeroSign x y z = zeroSign u v w := by
    apply Bool.eq_iff_iff.mpr
    rw [zeroSign_iff, zeroSign_iff]
    simp only [p.mem_iff]
  exact ⟨eq, by rw [totalSign, totalSign, eq, same]⟩

/-- Permute the complete pairs of rates and weights. Both reports
produce the same word even with different initial scratch contents. -/
theorem all_orders (x y z : Rate) (a : U64) (d : U32)
    (hx : Normal x) (hy : Normal y) (hz : Normal z)
    (ha : exponent a < 2047) (pos : 0 < d.val) :
    ∃ word, Correct (scaled x y z a d) (productSign x y z a) word ∧
      ∀ u v w, [x, y, z].Perm [u, v, w] → ∀ buf : Scratch, report u v w a d buf = ok word := by
  obtain ⟨word, _, correct⟩ := spec_imp_exists
    (weighted_total x y z a d (Array.repeat 140#usize 0#u64) hx hy hz ha pos)
  refine ⟨word, correct, ?_⟩
  intro u v w perm buf
  have normals : ∀ t ∈ [u, v, w], Normal t := by
    simp only [← perm.mem_iff]
    simp [hx, hy, hz]
  obtain ⟨out, run, other⟩ := spec_imp_exists (weighted_total u v w a d buf
    (normals _ (by simp)) (normals _ (by simp)) (normals _ (by simp)) ha pos)
  obtain ⟨eq, sign⟩ := identical perm
  rw [scaled, productSign, ← eq, ← sign] at other
  rw [other.unique correct] at run
  exact run

end Stage

/-- info: 'Navier.ExactSumCapture.Stage.all_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.all_orders

end
end Navier.ExactSumCapture
