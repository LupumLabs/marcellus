import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ChainPeel
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimForm

/-! The bubble chains of the one-dimensional hat and bubble matrix `OneDim.xForm`.

For degree `p ≥ 3` the bubbles of cell `c / 2` with offset (degree minus two) of parity `c % 2`
form chain `c < 6`, of length `(p - c % 2) / 2`, listed from the highest degree down to the root of
offset `c % 2`. This module fixes their coordinates, characterizes chain membership by the cell and
offset parity of a coordinate, and reads from the zero pattern of `xForm` (closed-form entries; no
integral is formalized) the facts static condensation needs: a chain block is tridiagonal, a chain
coordinate other than the root has no entry outside its chain, a root has no entry at a bubble of
another chain, a root meets only the two hats of its cell, and hats two apart do not meet. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

namespace OneDim

open Finset Matrix

/-- Length `(p - c % 2) / 2` of chain `c`. -/
def chainLength (p c : ℕ) : ℕ := (p - c % 2) / 2

/-- Offset `c % 2 + 2 (chainLength p c - 1 - s)` of position `s` of chain `c`, tail first; the
root offset `c % 2` for `s ≥ chainLength p c - 1` (`chainOffset_of_le`). -/
def chainOffset (p c s : ℕ) : ℕ := c % 2 + 2 * (chainLength p c - 1 - s)

/-- Coordinate `4 + (c / 2) (p - 1) + chainOffset p c s` of position `s` of chain `c`. -/
def chainCoord (p c s : ℕ) : ℕ := 4 + c / 2 * (p - 1) + chainOffset p c s

theorem chainOffset_of_le {p c s : ℕ} (hs : chainLength p c ≤ s + 1) :
    chainOffset p c s = c % 2 := by
  unfold chainOffset
  omega

theorem chainOffset_lt {p c s : ℕ} (hp : 3 ≤ p) (hs : s < chainLength p c) :
    chainOffset p c s < p - 1 := by
  unfold chainOffset
  unfold chainLength at hs ⊢
  have := Nat.mod_lt c (show 0 < 2 by norm_num)
  omega

theorem chainCoord_lt {p c s : ℕ} (hp : 3 ≤ p) (hc : c < 6) (hs : s < chainLength p c) :
    chainCoord p c s < 3 * p + 1 := by
  have ho := chainOffset_lt hp hs
  have hcell : c / 2 ≤ 2 := by omega
  unfold chainCoord
  have : c / 2 * (p - 1) ≤ 2 * (p - 1) := Nat.mul_le_mul_right _ hcell
  omega

theorem chainLength_pos {p c : ℕ} (hp : 3 ≤ p) : 0 < chainLength p c := by
  unfold chainLength
  have := Nat.mod_lt c (show 0 < 2 by norm_num)
  omega

/-- The coordinates of chain `c < 6` in `Fin (3 p + 1)`. -/
def chainIdx (p c : ℕ) (hp : 3 ≤ p) (hc : c < 6) : Fin (chainLength p c) → Fin (3 * p + 1) :=
  fun s => ⟨chainCoord p c s, chainCoord_lt hp hc s.2⟩

theorem chainIdx_injective {p c : ℕ} (hp : 3 ≤ p) (hc : c < 6) :
    Function.Injective (chainIdx p c hp hc) := by
  intro s t h
  have h' : chainCoord p c s = chainCoord p c t := congrArg Fin.val h
  unfold chainCoord chainOffset at h'
  have := s.2
  have := t.2
  exact Fin.ext (by omega)

/-- Coordinate `k` lies in chain `c`: a bubble of cell `c / 2` whose offset has parity `c % 2`;
false for `c ≥ 6` when `3 ≤ p` (`not_inChain_of_le`). -/
def InChain (p c : ℕ) (k : Fin (3 * p + 1)) : Prop :=
  4 ≤ (k : ℕ) ∧ ((k : ℕ) - 4) / (p - 1) = c / 2 ∧ ((k : ℕ) - 4) % (p - 1) % 2 = c % 2

instance (p c : ℕ) (k : Fin (3 * p + 1)) : Decidable (InChain p c k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A bubble coordinate splits as `4 + cell (p - 1) + offset` with `cell ≤ 2` and
`offset < p - 1`. -/
theorem bubble_split {p : ℕ} (hp : 3 ≤ p) (k : Fin (3 * p + 1)) (hk : 4 ≤ (k : ℕ)) :
    (k : ℕ) = 4 + ((k : ℕ) - 4) / (p - 1) * (p - 1) + ((k : ℕ) - 4) % (p - 1) ∧
      ((k : ℕ) - 4) / (p - 1) ≤ 2 ∧ ((k : ℕ) - 4) % (p - 1) < p - 1 := by
  have hk2 := k.2
  generalize (k : ℕ) = K at hk hk2 ⊢
  have hp1 : 0 < p - 1 := by omega
  have hdm := Nat.div_add_mod (K - 4) (p - 1)
  have hmod := Nat.mod_lt (K - 4) hp1
  have hcomm : (K - 4) / (p - 1) * (p - 1) = (p - 1) * ((K - 4) / (p - 1)) := Nat.mul_comm _ _
  refine ⟨by omega, ?_, hmod⟩
  by_contra h
  have : (p - 1) * 3 ≤ (p - 1) * ((K - 4) / (p - 1)) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem not_inChain_of_le {p c : ℕ} (hp : 3 ≤ p) (hc : 6 ≤ c) (k : Fin (3 * p + 1)) :
    ¬ InChain p c k := fun ⟨hk, hcell, _⟩ => by
  have := (bubble_split hp k hk).2.1
  omega

theorem inChain_chainIdx {p c : ℕ} (hp : 3 ≤ p) (hc : c < 6) (s : Fin (chainLength p c)) :
    InChain p c (chainIdx p c hp hc s) := by
  have ho := chainOffset_lt hp s.2
  obtain ⟨d, m⟩ := bubble_decode (c := c / 2) ho
  refine ⟨by simp only [chainIdx, chainCoord]; omega, ?_, ?_⟩
  · simpa [chainIdx, chainCoord] using d
  · simp only [chainIdx, chainCoord, m]
    unfold chainOffset
    omega

theorem inChain_iff {p c : ℕ} (hp : 3 ≤ p) (hc : c < 6) (k : Fin (3 * p + 1)) :
    InChain p c k ↔ ∃ s, chainIdx p c hp hc s = k := by
  refine ⟨fun ⟨hk, hcell, hpar⟩ => ?_, fun ⟨s, hs⟩ => hs ▸ inChain_chainIdx hp hc s⟩
  obtain ⟨hsplit, -, hoff⟩ := bubble_split hp k hk
  set off := ((k : ℕ) - 4) % (p - 1)
  have hlen : (off - c % 2) / 2 < chainLength p c := by
    unfold chainLength
    have := Nat.mod_lt c (show 0 < 2 by norm_num)
    omega
  refine ⟨⟨chainLength p c - 1 - (off - c % 2) / 2, by omega⟩, Fin.ext ?_⟩
  simp only [chainIdx, chainCoord, chainOffset]
  rw [hcell] at hsplit
  have := Nat.mod_lt c (show 0 < 2 by norm_num)
  omega

/-- Every bubble coordinate lies in the chain numbered by twice its cell plus its offset parity. -/
theorem inChain_cover {p : ℕ} (hp : 3 ≤ p) (k : Fin (3 * p + 1)) (hk : 4 ≤ (k : ℕ)) :
    ∃ c < 6, InChain p c k := by
  obtain ⟨-, hcell, -⟩ := bubble_split hp k hk
  refine ⟨2 * (((k : ℕ) - 4) / (p - 1)) + ((k : ℕ) - 4) % (p - 1) % 2, by omega, hk, ?_, ?_⟩ <;>
    omega

theorem inChain_unique {p c c' : ℕ} {k : Fin (3 * p + 1)} (h : InChain p c k)
    (h' : InChain p c' k) : c = c' := by
  obtain ⟨-, h1, h2⟩ := h
  obtain ⟨-, h1', h2'⟩ := h'
  omega

/-- The real cast of `xForm p Q hp`. -/
def xReal (p Q : ℕ) (hp : 0 < p) : Matrix (Fin (3 * p + 1)) (Fin (3 * p + 1)) ℝ :=
  (xForm p Q hp).map (↑)

theorem xReal_symm (p Q : ℕ) (hp : 0 < p) : (xReal p Q hp).IsSymm :=
  Matrix.IsSymm.map (Matrix.ext fun i k => xForm_symm p Q hp k i) _

theorem xReal_zero {p Q : ℕ} {hp : 0 < p} {i k : Fin (3 * p + 1)} (h : xForm p Q hp i k = 0) :
    xReal p Q hp i k = 0 := by
  simp [xReal, h]

/-- Non-adjacent positions of one chain have a zero entry. -/
theorem xForm_chain_gap {p Q c : ℕ} (hp : 3 ≤ p) (hc : c < 6) (s t : Fin (chainLength p c))
    (hst : (s : ℕ) + 1 < t) :
    xForm p Q (by omega) (chainIdx p c hp hc s) (chainIdx p c hp hc t) = 0 := by
  refine xForm_bubbles_zero _ _ (c := c / 2) (c' := c / 2) (o := chainOffset p c s)
    (o' := chainOffset p c t) rfl rfl (chainOffset_lt hp s.2) (chainOffset_lt hp t.2)
    (Or.inr ?_)
  unfold chainOffset
  have := t.2
  omega

/-- A chain coordinate other than the root has a zero entry outside its chain. -/
theorem xForm_chain_off {p Q c : ℕ} (hp : 3 ≤ p) (hc : c < 6) (s : Fin (chainLength p c))
    (hs : (s : ℕ) + 1 < chainLength p c) (k : Fin (3 * p + 1)) (hk : ¬ InChain p c k) :
    xForm p Q (by omega) (chainIdx p c hp hc s) k = 0 := by
  have hoff2 : 2 ≤ chainOffset p c s := by
    unfold chainOffset
    omega
  by_cases hk4 : 4 ≤ (k : ℕ)
  · obtain ⟨hsplit, -, hmod⟩ := bubble_split hp k hk4
    refine xForm_bubbles_zero _ _ (c := c / 2) (o := chainOffset p c s) rfl hsplit
      (chainOffset_lt hp s.2) hmod ?_
    by_cases hcell : c / 2 = ((k : ℕ) - 4) / (p - 1)
    · right
      have hpar : ((k : ℕ) - 4) % (p - 1) % 2 ≠ c % 2 := fun h => hk ⟨hk4, hcell.symm, h⟩
      unfold chainOffset at hoff2 ⊢
      omega
    · exact Or.inl hcell
  · rw [xForm_symm]
    exact xForm_hat_bubble_zero _ _ (c := c / 2) (o := chainOffset p c s) (by omega) rfl
      (chainOffset_lt hp s.2) (Or.inl hoff2)

/-- The root of chain `c`. -/
def chainRoot (p c : ℕ) (hp : 3 ≤ p) (hc : c < 6) : Fin (3 * p + 1) :=
  chainIdx p c hp hc ⟨chainLength p c - 1, by have := chainLength_pos (c := c) hp; omega⟩

theorem chainRoot_val (p c : ℕ) (hp : 3 ≤ p) (hc : c < 6) :
    (chainRoot p c hp hc : ℕ) = 4 + c / 2 * (p - 1) + c % 2 := by
  simp [chainRoot, chainIdx, chainCoord, chainOffset]

/-- A root has a zero entry at every bubble outside its chain. -/
theorem xForm_root_bubble {p Q c : ℕ} (hp : 3 ≤ p) (hc : c < 6) (k : Fin (3 * p + 1))
    (hk4 : 4 ≤ (k : ℕ)) (hk : ¬ InChain p c k) :
    xForm p Q (by omega) (chainRoot p c hp hc) k = 0 := by
  obtain ⟨hsplit, -, hmod⟩ := bubble_split hp k hk4
  have hpar2 := Nat.mod_lt c (show 0 < 2 by norm_num)
  refine xForm_bubbles_zero _ _ (c := c / 2) (o := c % 2) (chainRoot_val p c hp hc) hsplit
    (by omega) hmod ?_
  by_cases hcell : c / 2 = ((k : ℕ) - 4) / (p - 1)
  · right
    have hpar : ((k : ℕ) - 4) % (p - 1) % 2 ≠ c % 2 := fun h => hk ⟨hk4, hcell.symm, h⟩
    omega
  · exact Or.inl hcell

/-- A root meets only the two hats of its cell. -/
theorem xForm_root_hat {p Q c : ℕ} (hp : 3 ≤ p) (hc : c < 6) (h : Fin (3 * p + 1))
    (hh : (h : ℕ) < 4) (hne : (h : ℕ) ≠ c / 2 ∧ (h : ℕ) ≠ c / 2 + 1) :
    xForm p Q (by omega) (chainRoot p c hp hc) h = 0 := by
  rw [xForm_symm]
  have hpar2 := Nat.mod_lt c (show 0 < 2 by norm_num)
  exact xForm_hat_bubble_zero _ _ (c := c / 2) (o := c % 2) hh (chainRoot_val p c hp hc)
    (by omega) (Or.inr hne)

end OneDim

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
