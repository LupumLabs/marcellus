import Navier.CyclicTail.OrbitMetric
import Navier.CyclicTail.FiveData.TwoColor

/-! The rounded metric on shells three and four. Only the four representative
triangles are stored. Project onto cyclic symmetry after decoding the words. -/

namespace Navier.CyclicTail.Lattice.Relaxation.TwoColor

open Five
open scoped InnerProductSpace

set_option autoImplicit false

private def slot (table : ℕ) (u : Key) : ℕ :=
  let code := ((u.1 0).toNat * 36 + (u.1 1).toNat * 6 + (u.1 2).toNat) * 3 + u.2.val
  (table >>> (8 * code)) % 256

/-- Slots interleave the two colors. Each triangle uses its own column ranks. -/
private def unpack (table : ℕ) (row : ℕ → ℕ) (u v : Key) : ℤ :=
  let i := slot table u
  let j := slot table v
  let w : ℕ := (row (max i j) >>> (32 * (min i j / 2))) % 2 ^ 32
  if w < 2 ^ 31 then w else (w : ℤ) - 2 ^ 32

private theorem unpack_symm (table : ℕ) (row : ℕ → ℕ) (u v : Key) :
    unpack table row u v = unpack table row v u := by
  simp only [unpack, max_comm (slot table u), min_comm (slot table u)]

/-- Constant sectors have three representatives in the sum. Mixed sectors have one. -/
private def seed (σ : Sector) (u v : Key) : ℤ :=
  match σ 0, σ 1, σ 2 with
  | false, false, false => unpack slots000 row000 u v
  | false, false, true => 3 * unpack slots001 row001 u v
  | false, true, true => 3 * unpack slots011 row011 u v
  | true, true, true => unpack slots111 row111 u v
  | _, _, _ => 0

private theorem seed_symm (σ : Sector) (u v : Key) : seed σ u v = seed σ v u := by
  unfold seed
  split <;> simp only [unpack_symm _ _ u v]

private def evenSite (u : Key) : Bool :=
  decide ((u.1 0 + u.1 1 + u.1 2) % 2 = 0)

private theorem same_color (u v : Key) :
    evenSite u = evenSite v ↔ color u.1 = color v.1 := by
  simp only [evenSite, color, Fin.sum_univ_three]
  split_ifs <;> simp_all <;> norm_num

/-- Numerator at scale 3 × 2³². Enforce both masks independently of the table. -/
def numerator (σ : Sector) (u v : Key) : ℤ :=
  if outsideCube 4 u.1 ∨ outsideCube 4 v.1 ∨ evenSite u ≠ evenSite v then 0
  else ∑ r : Fin 3, seed (turn r σ) (rotate r u) (rotate r v)

private theorem cyclic (s : Fin 3) (σ : Sector) (u v : Key) :
    numerator (turn s σ) (rotate s u) (rotate s v) = numerator σ u v := by
  have out (w : Key) : outsideCube 4 (rotate s w).1 ↔ outsideCube 4 w.1 :=
    outside_mode s (fun _ => true) 4 w.1
  have eq (w : Key) : evenSite (rotate s w) = evenSite w :=
    (same_color _ _).mpr (rotate_checker s w)
  simp only [numerator, out, eq, turn_add, rotate_add]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft s) (fun r => seed (turn r σ) (rotate r u) (rotate r v))

def correction (σ : Sector) (u v : Key) : ℚ :=
  (numerator σ u v : ℚ) / (3 * 2 ^ 32)

noncomputable def block : OrbitBlock where
  entry σ u v := correction σ u v
  symm σ u v := by
    have eq : numerator σ u v = numerator σ v u := by
      unfold numerator
      simp only [show (outsideCube 4 u.1 ∨ outsideCube 4 v.1 ∨ evenSite u ≠ evenSite v) ↔
        (outsideCube 4 v.1 ∨ outsideCube 4 u.1 ∨ evenSite v ≠ evenSite u) by
          rw [ne_comm]; tauto]
      simp only [seed_symm _ (rotate _ u) (rotate _ v)]
    simp only [correction, eq]
  support σ u v h := by simp [correction, numerator, h]
  parity σ u v h := by simp [correction, numerator, mt (same_color u v).mp h]
  cyclic r σ u v := by simp only [correction, cyclic]

theorem candidate : SectorCandidate block.metric := block.candidate

theorem pairing {σ : Sector} {u v : Key} (hu : valid σ u) (hv : valid σ v) :
    ⟪block.metric (column σ v), column σ u⟫_ℝ =
      (if u = v then (mult u.1 : ℝ) else 0) + (correction σ u v : ℝ) :=
  block.column_pair hu hv

-- Unequal orbit masses, one negative word, and a nontrivial sector stabilizer.
example : numerator ![false, false, false] (![0, 1, 4], 1) (![0, 0, 3], 0) = -63071568 := by
  decide +kernel

example : numerator ![false, false, true] (![0, 0, 3], 0) (![0, 1, 4], 1) = -58688775 := by
  decide +kernel

example : numerator ![false, true, true] (![0, 1, 3], 0) (![0, 0, 4], 1) = -42683070 := by
  decide +kernel

example : numerator ![true, true, true] (![0, 1, 4], 0) (![0, 0, 3], 1) = -27762990 := by
  decide +kernel

end Navier.CyclicTail.Lattice.Relaxation.TwoColor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.candidate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.candidate

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.pairing
