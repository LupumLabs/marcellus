import Navier.CyclicTail.Direct
import Navier.FourierSchurCapture.Direct

/-! Bind each accepted integer factor to its corrected Fourier sector. -/

namespace Navier.CyclicTail.Lattice.Direct

open Aeneas Aeneas.Std NavierFourierSchurCapture hom_poly.schur hom_poly.kernel
open Navier.FourierSchurCapture

set_option autoImplicit false

/-- The columns may be unnormalized. Their coverage, cross terms and
entry enclosures belong to the stencil proof, independently of the factors. -/
theorem of_replay {N : ℕ} {q t : ℝ} {w : Wave → ℝ} {c : Wave → Wave → ℝ}
    (gap : t < q) (hq : 0 ≤ q) (rows : DirectRows N t w c)
    {σ : Type*} [Fintype σ] (n : σ → ℕ) (P : ∀ s, Fin (n s) → Lattice)
    (span : ∀ u, exterior N u = 0 → ∃ x : ∀ s, Fin (n s) → ℝ,
      exterior 2 u = ∑ s, ∑ i, x s i • P s i)
    (orth : ∀ s r, s ≠ r → ∀ i j, entry N q t (P s i) (P r j) = 0)
    (M Z : ∀ s, Fin (n s) → Fin (n s) → ℤ)
    (matrix factor : σ → Slice I64) (size : σ → Usize)
    (hm : ∀ s, RowMajor (M s) (matrix s)) (hz : ∀ s, RowMajor (Z s) (factor s))
    (hn : ∀ s, (size s).val = n s)
    (rounding : ∀ s i j, |2 ^ 80 * entry N q t (P s i) (P s j) -
      2 ^ 32 * (M s i j : ℝ)| ≤ 2 ^ 31)
    (run : ∀ s, check_direct_gram (matrix s) (factor s) (size s) = Result.ok HomStatus.Ok) :
    Direct N q t := by
  refine of_sectors gap hq rows P M Z span orth fun s => ?_
  exact check_direct_gram_sound _ (hm s) (hz s) (hn s)
    (fun i j => entry_symm (P s i) (P s j)) (rounding s) (run s)

end Navier.CyclicTail.Lattice.Direct

/-- info: 'Navier.CyclicTail.Lattice.Direct.of_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Direct.of_replay
