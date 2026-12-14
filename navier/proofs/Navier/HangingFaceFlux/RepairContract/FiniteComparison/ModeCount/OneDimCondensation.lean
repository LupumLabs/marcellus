import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.OneDimChains

/-! Static condensation of `OneDim.xForm` onto its hats and the inertia from continuants.

For `2 ≤ p`, `xForm p Q hp` is not tridiagonal in any ordering of its coordinates: the hats `0`,
`1` and the degree-two bubble of cell `0` are pairwise coupled (`xForm_triangle`), a triangle in
its sparsity graph, and the sparsity graph of a tridiagonal matrix is a path. At `p = 1` it is
the four hats alone, coupled only when adjacent. Its entries are the closed formulas of
`OneDim.xForm`; no integral is formalized.

The reduction (`xForm_continuants`, `3 ≤ p`): condense the six bubble chains of `OneDimChains` one
after another with `peel`. Each chain is tridiagonal with off-diagonals `chainOff`, the entries
`-h/(2 j + 1)` between degrees `j` and `j + 2`, nonzero (`chainOff_ne_zero`), and only its root
meets the rest, through the two hats of its cell, so condensing it changes only the hat block, by
`chainRatio c` times the outer product of the root row (`condensed`, `hatShift`). What remains is
the hat block, tridiagonal with diagonal `hatDiag` and off-diagonal `hatOff`, condensed by `peel`
with no attachment. If every bubble chain has a nonzero last continuant and `hatOff i ≠ 0` for
`i < 3`, then `sigNeg` of `xForm` cast to `ℝ` is `chainNeg`, the number of sign changes of the
seven continuant sequences after deleting zeros; its radical has dimension `chainNull`, which is
`1` when the last hat continuant is zero and `0` otherwise; and
`sigPos + chainNeg + chainNull = 3 p + 1`. The hypotheses and counts are rational arithmetic on
`O(p)` entries. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

namespace OneDim

noncomputable section

open Finset Matrix QuadraticMap Module

/-- Entry `(i, k)` of `xForm p Q hp` when `i, k < 3 p + 1`, and `0` otherwise. -/
def xAt (p Q : ℕ) (hp : 0 < p) (i k : ℕ) : ℚ :=
  if h : i < 3 * p + 1 ∧ k < 3 * p + 1 then xForm p Q hp ⟨i, h.1⟩ ⟨k, h.2⟩ else 0

theorem xAt_fin (p Q : ℕ) (hp : 0 < p) (i k : Fin (3 * p + 1)) :
    xAt p Q hp i k = xForm p Q hp i k := by
  simp [xAt, i.2, k.2]

theorem xAt_symm (p Q : ℕ) (hp : 0 < p) (i k : ℕ) : xAt p Q hp i k = xAt p Q hp k i := by
  unfold xAt
  by_cases h : i < 3 * p + 1 ∧ k < 3 * p + 1
  · rw [dif_pos h, dif_pos h.symm, xForm_symm]
  · rw [dif_neg h, dif_neg fun h' => h h'.symm]

theorem xAt_hats_zero (p Q : ℕ) (hp : 0 < p) {h h' : ℕ} (hh : h < 4) (hh' : h' < 4)
    (hd : h + 2 ≤ h' ∨ h' + 2 ≤ h) : xAt p Q hp h h' = 0 := by
  rw [xAt, dif_pos ⟨by omega, by omega⟩]
  exact xForm_hats_zero _ _ hh hh' hd

/-- Diagonal of chain `c` at position `s < chainLength p c`, and `0` past the chain. -/
def chainDiag (p Q : ℕ) (hp : 0 < p) (c s : ℕ) : ℚ :=
  if s < chainLength p c then xAt p Q hp (chainCoord p c s) (chainCoord p c s) else 0

/-- Entry of chain `c` between positions `s` and `s + 1` when `s + 1 < chainLength p c`, and `0`
otherwise. -/
def chainOff (p Q : ℕ) (hp : 0 < p) (c s : ℕ) : ℚ :=
  if s + 1 < chainLength p c then xAt p Q hp (chainCoord p c s) (chainCoord p c (s + 1)) else 0

/-- Root ratio of chain `c`. -/
def chainRatio (p Q : ℕ) (hp : 0 < p) (c : ℕ) : ℚ :=
  rootRatio (chainDiag p Q hp c) (chainOff p Q hp c) (chainLength p c)

/-- Shift of the hat block after condensing chains `c < m`: the sum of `chainRatio c` times the
root entries at `h` and `h'`. -/
def hatShift (p Q : ℕ) (hp : 0 < p) (m h h' : ℕ) : ℚ :=
  ∑ c ∈ range m, chainRatio p Q hp c * xAt p Q hp (chainCoord p c (chainLength p c - 1)) h *
    xAt p Q hp (chainCoord p c (chainLength p c - 1)) h'

/-- `xForm p Q hp` after condensing chains `c < m`: zero on their rows and columns, the hat block
shifted by `hatShift`, unchanged elsewhere. -/
def condensed (p Q : ℕ) (hp : 0 < p) (m : ℕ) : Matrix (Fin (3 * p + 1)) (Fin (3 * p + 1)) ℚ :=
  fun k l => if (∃ c < m, InChain p c k) ∨ (∃ c < m, InChain p c l) then 0
    else if (k : ℕ) < 4 ∧ (l : ℕ) < 4 then xForm p Q hp k l - hatShift p Q hp m k l
    else xForm p Q hp k l

/-- Diagonal of the condensed hat block at hat `h < 4`, and `0` otherwise. -/
def hatDiag (p Q : ℕ) (hp : 0 < p) (h : ℕ) : ℚ :=
  if h < 4 then xAt p Q hp h h - hatShift p Q hp 6 h h else 0

/-- Entry of the condensed hat block between hats `h` and `h + 1 < 4`, and `0` otherwise. -/
def hatOff (p Q : ℕ) (hp : 0 < p) (h : ℕ) : ℚ :=
  if h + 1 < 4 then xAt p Q hp h (h + 1) - hatShift p Q hp 6 h (h + 1) else 0

/-- Sign changes, after deleting zeros, of the continuants of chain `c`. -/
def chainVar (p Q : ℕ) (hp : 0 < p) (c : ℕ) : ℕ :=
  variations (contList (chainDiag p Q hp c) (chainOff p Q hp c) (chainLength p c))

/-- Sign changes, after deleting zeros, of the continuants of the six bubble chains plus those of
the condensed hat block. -/
def chainNeg (p Q : ℕ) (hp : 0 < p) : ℕ :=
  ∑ c ∈ range 6, chainVar p Q hp c + variations (contList (hatDiag p Q hp) (hatOff p Q hp) 4)

/-- `1` if the last continuant of the condensed hat block is zero, `0` otherwise. -/
def chainNull (p Q : ℕ) (hp : 0 < p) : ℕ :=
  if cont (hatDiag p Q hp) (hatOff p Q hp) 4 = 0 then 1 else 0

/-- The real form of `condensed p Q hp m`. -/
def condensedForm (p Q : ℕ) (hp : 0 < p) (m : ℕ) : QuadraticForm ℝ (Fin (3 * p + 1) → ℝ) :=
  ((condensed p Q hp m).map ((↑) : ℚ → ℝ)).toQuadraticForm'

section Condense

variable {p : ℕ} (Q : ℕ) (hp : 0 < p) (h3 : 3 ≤ p)

theorem hatShift_symm (m h h' : ℕ) : hatShift p Q hp m h h' = hatShift p Q hp m h' h :=
  sum_congr rfl fun _ _ => by ring

theorem condensed_symm (m : ℕ) : (condensed p Q hp m).IsSymm := by
  ext k l
  simp only [transpose_apply, condensed, hatShift_symm Q hp m k, xForm_symm p Q hp k, or_comm,
    and_comm]

include h3 in
theorem not_earlier {m : ℕ} (hm : m < 6) (s : Fin (chainLength p m)) :
    ¬ ∃ c < m, InChain p c (chainIdx p m h3 hm s) := fun ⟨c, hc, h⟩ =>
  absurd (inChain_unique h (inChain_chainIdx h3 hm s)) (by omega)

theorem four_le_of_inChain {c : ℕ} {k : Fin (3 * p + 1)} (h : InChain p c k) : 4 ≤ (k : ℕ) := h.1

include h3 in
/-- Rows of chain `m` are rows of `xForm` at columns outside the earlier chains. -/
theorem condensed_chain {m : ℕ} (hm : m < 6) (s : Fin (chainLength p m)) (l : Fin (3 * p + 1))
    (hl : ¬ ∃ c < m, InChain p c l) :
    condensed p Q hp m (chainIdx p m h3 hm s) l = xForm p Q hp (chainIdx p m h3 hm s) l := by
  have h4 := four_le_of_inChain (inChain_chainIdx h3 hm s)
  simp only [condensed]
  rw [if_neg (not_or.mpr ⟨not_earlier h3 hm s, hl⟩), if_neg (by omega)]

include h3 in
theorem condensed_succ {m : ℕ} (hm : m < 6) (k l : Fin (3 * p + 1)) :
    condensed p Q hp (m + 1) k l = if InChain p m k ∨ InChain p m l then 0 else
      condensed p Q hp m k l - chainRatio p Q hp m * condensed p Q hp m (chainRoot p m h3 hm) k *
        condensed p Q hp m (chainRoot p m h3 hm) l := by
  have hlt : ∀ x, (∃ c < m + 1, InChain p c x) ↔ (∃ c < m, InChain p c x) ∨ InChain p m x :=
    fun x => ⟨fun ⟨c, hc, h⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hc).elim
      (fun h' => Or.inl ⟨c, h', h⟩) (fun h' => Or.inr (h' ▸ h)),
      fun h => h.elim (fun ⟨c, hc, h⟩ => ⟨c, by omega, h⟩) (fun h => ⟨m, by omega, h⟩)⟩
  have hZ : ∀ x, (∃ c < m, InChain p c x) → condensed p Q hp m (chainRoot p m h3 hm) x = 0 :=
    fun x hx => by simp only [condensed]; rw [if_pos (Or.inr hx)]
  by_cases hk : InChain p m k ∨ InChain p m l
  · rw [if_pos hk]
    have hk' := hk.elim (fun h => Or.inl ((hlt k).mpr (Or.inr h)))
      (fun h => Or.inr ((hlt l).mpr (Or.inr h)))
    simp only [condensed]
    rw [if_pos hk']
  rw [if_neg hk]
  by_cases he : (∃ c < m, InChain p c k) ∨ (∃ c < m, InChain p c l)
  · have h0 : condensed p Q hp m k l = 0 := by simp only [condensed]; rw [if_pos he]
    have h1 : condensed p Q hp (m + 1) k l = 0 := by
      have he' := he.elim (fun h => Or.inl ((hlt k).mpr (Or.inl h)))
        (fun h => Or.inr ((hlt l).mpr (Or.inl h)))
      simp only [condensed]
      rw [if_pos he']
    rw [h0, h1]
    rcases he with h | h
    · rw [hZ k h]; ring
    · rw [hZ l h]; ring
  have hR : ∀ x, ¬ (∃ c < m, InChain p c x) →
      condensed p Q hp m (chainRoot p m h3 hm) x = xForm p Q hp (chainRoot p m h3 hm) x :=
    fun x hx => condensed_chain Q hp h3 hm _ x hx
  rw [hR k (fun h => he (Or.inl h)), hR l (fun h => he (Or.inr h))]
  simp only [condensed]
  rw [if_neg (by
    rw [hlt, hlt]
    rintro ((h | h) | (h | h))
    exacts [he (Or.inl h), hk (Or.inl h), he (Or.inr h), hk (Or.inr h)]), if_neg he]
  split_ifs with hh
  · simp only [hatShift, sum_range_succ, ← xAt_fin]
    simp only [chainRoot, chainIdx]
    ring
  · have hz : xForm p Q hp (chainRoot p m h3 hm) k = 0 ∨
        xForm p Q hp (chainRoot p m h3 hm) l = 0 := by
      by_cases hk4 : (k : ℕ) < 4
      · exact Or.inr (xForm_root_bubble h3 hm l (by omega) (fun h => hk (Or.inr h)))
      · exact Or.inl (xForm_root_bubble h3 hm k (by omega) (fun h => hk (Or.inl h)))
    rcases hz with hz | hz <;> rw [hz] <;> ring

include h3 in
theorem chainDiag_eq {m : ℕ} (hm : m < 6) (s : Fin (chainLength p m)) :
    chainDiag p Q hp m s = xForm p Q hp (chainIdx p m h3 hm s) (chainIdx p m h3 hm s) := by
  rw [chainDiag, if_pos s.2, ← xAt_fin]
  rfl

include h3 in
theorem chainOff_eq {m : ℕ} (hm : m < 6) (s t : Fin (chainLength p m)) (h : (t : ℕ) = s + 1) :
    chainOff p Q hp m s = xForm p Q hp (chainIdx p m h3 hm s) (chainIdx p m h3 hm t) := by
  rw [chainOff, if_pos (h ▸ t.2), ← xAt_fin]
  simp only [chainIdx, h]

include h3 in
theorem chainOff_ne_zero {c : ℕ} (hc : c < 6) (i : ℕ) (hi : i + 1 < chainLength p c) :
    chainOff p Q hp c i ≠ 0 := by
  have hoff : chainOffset p c i = chainOffset p c (i + 1) + 2 := by
    unfold chainOffset
    omega
  have ho := chainOffset_lt h3 (show i < chainLength p c by omega)
  rw [chainOff, if_pos hi, xAt_symm]
  have e := xAt_fin p Q hp ⟨chainCoord p c (i + 1), chainCoord_lt h3 hc hi⟩
    ⟨chainCoord p c i, chainCoord_lt h3 hc (by omega)⟩
  rw [show xAt p Q hp (chainCoord p c (i + 1)) (chainCoord p c i) = _ from e]
  exact xForm_bubble_step_ne_zero _ _ (c := c / 2) (o := chainOffset p c (i + 1)) rfl
    (by simp only [chainCoord]; omega) (by omega)

include h3 in
/-- Condensing chain `m < 6` of `condensed m` with `peel` gives `condensed (m + 1)`. -/
theorem peel_chain {m : ℕ} (hm : m < 6)
    (hcont : cont (chainDiag p Q hp m) (chainOff p Q hp m) (chainLength p m) ≠ 0) :
    sigNeg (condensedForm p Q hp m) = chainVar p Q hp m + sigNeg (condensedForm p Q hp (m + 1)) ∧
      sigPos (condensedForm p Q hp m) + chainVar p Q hp m =
        chainLength p m + sigPos (condensedForm p Q hp (m + 1)) ∧
      finrank ℝ (condensedForm p Q hp m).radical + chainLength p m =
        finrank ℝ (condensedForm p Q hp (m + 1)).radical := by
  obtain ⟨c1, c2, c3⟩ := cont_ratCast (chainDiag p Q hp m) (chainOff p Q hp m) (chainLength p m)
  have hz : cont (fun i => (chainDiag p Q hp m i : ℝ)) (fun i => (chainOff p Q hp m i : ℝ))
      (chainLength p m) ≠ 0 := by
    rw [c1]
    exact_mod_cast hcont
  have hiff : ∀ x, (∃ s, chainIdx p m h3 hm s = x) ↔ InChain p m x :=
    fun x => (inChain_iff h3 hm x).symm
  obtain ⟨n0, p0, z0⟩ := peel ((condensed p Q hp m).map ((↑) : ℚ → ℝ))
    ((condensed p Q hp (m + 1)).map ((↑) : ℚ → ℝ)) ((condensed_symm Q hp m).map _)
    (chainIdx p m h3 hm) (chainIdx_injective h3 hm) (chainLength_pos h3)
    (fun i => (chainDiag p Q hp m i : ℝ)) (fun i => (chainOff p Q hp m i : ℝ))
    (fun s t => by
      rw [map_apply, condensed_chain Q hp h3 hm s _ (not_earlier h3 hm t)]
      simp only [tridiag]
      split_ifs with e1 e2 e3
      · obtain rfl := Fin.ext e1
        rw [chainDiag_eq Q hp h3 hm s]
      · rw [chainOff_eq Q hp h3 hm s t e2]
      · rw [chainOff_eq Q hp h3 hm t s e3, xForm_symm]
      · rcases Nat.lt_or_gt_of_ne e1 with h | h
        · rw [xForm_chain_gap h3 hm s t (by omega), Rat.cast_zero]
        · rw [xForm_symm, xForm_chain_gap h3 hm t s (by omega), Rat.cast_zero])
    (fun s hs k hk => by
      have hk' : ¬ InChain p m k := fun h => hk _ ((hiff k).mpr h).choose_spec
      rw [map_apply]
      by_cases he : ∃ c < m, InChain p c k
      · simp only [condensed]
        rw [if_pos (Or.inr he), Rat.cast_zero]
      · rw [condensed_chain Q hp h3 hm s k he, xForm_chain_off h3 hm s hs k hk', Rat.cast_zero])
    (fun i hi => by exact_mod_cast chainOff_ne_zero Q hp h3 hm i hi) (Or.inl hz)
    (fun k l => by
      rw [map_apply, condensed_succ Q hp h3 hm k l, c3]
      simp only [map_apply, hiff]
      split_ifs
      · rw [Rat.cast_zero]
      · push_cast
        rfl)
  simp only [if_neg hz, c2, add_zero, zero_add] at n0 p0 z0
  exact ⟨n0, p0, z0⟩

theorem condensed_zero : condensed p Q hp 0 = xForm p Q hp := by
  ext k l
  simp [condensed, hatShift]

include h3 in
/-- The six bubble chains condensed in order. -/
theorem condense_bubbles
    (hcont : ∀ c < 6, cont (chainDiag p Q hp c) (chainOff p Q hp c) (chainLength p c) ≠ 0)
    (m : ℕ) (hm : m ≤ 6) :
    sigNeg (condensedForm p Q hp 0) =
        ∑ c ∈ range m, chainVar p Q hp c + sigNeg (condensedForm p Q hp m) ∧
      sigPos (condensedForm p Q hp 0) + ∑ c ∈ range m, chainVar p Q hp c =
        ∑ c ∈ range m, chainLength p c + sigPos (condensedForm p Q hp m) ∧
      finrank ℝ (condensedForm p Q hp 0).radical + ∑ c ∈ range m, chainLength p c =
        finrank ℝ (condensedForm p Q hp m).radical := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a1, a2, a3⟩ := ih (by omega)
    obtain ⟨b1, b2, b3⟩ := peel_chain Q hp h3 (by omega : m < 6) (hcont m (by omega))
    simp only [sum_range_succ]
    refine ⟨by omega, by omega, by omega⟩

include h3 in
theorem root_hat_zero {c : ℕ} (hc : c < 6) (h : ℕ) (hh : h < 4)
    (hne : h ≠ c / 2 ∧ h ≠ c / 2 + 1) :
    xAt p Q hp (chainCoord p c (chainLength p c - 1)) h = 0 := by
  have := xForm_root_hat (Q := Q) h3 hc ⟨h, by omega⟩ hh hne
  rw [← xAt_fin] at this
  exact this

include h3 in
/-- Condensing the hat block of `condensed 6` leaves the zero matrix. -/
theorem peel_hats (hhat : ∀ i, i + 1 < 4 → hatOff p Q hp i ≠ 0) :
    sigNeg (condensedForm p Q hp 6) = variations (contList (hatDiag p Q hp) (hatOff p Q hp) 4) ∧
      sigPos (condensedForm p Q hp 6) + variations (contList (hatDiag p Q hp) (hatOff p Q hp) 4) +
        chainNull p Q hp = 4 ∧
      finrank ℝ (condensedForm p Q hp 6).radical + 4 = chainNull p Q hp + (3 * p + 1) := by
  obtain ⟨c1, c2, -⟩ := cont_ratCast (hatDiag p Q hp) (hatOff p Q hp) 4
  have hle : 4 ≤ 3 * p + 1 := by omega
  have hfree : ∀ x : Fin (3 * p + 1), (x : ℕ) < 4 → ¬ ∃ c < 6, InChain p c x :=
    fun x hx ⟨_, _, h⟩ => by have := h.1; omega
  have hzero : ∀ x y : Fin (3 * p + 1), 4 ≤ (x : ℕ) ∨ 4 ≤ (y : ℕ) → condensed p Q hp 6 x y = 0 := by
    intro x y hxy
    simp only [condensed]
    rw [if_pos]
    rcases hxy with h | h
    · exact Or.inl (inChain_cover h3 x h)
    · exact Or.inr (inChain_cover h3 y h)
  have hhatE : ∀ s t : Fin 4, condensed p Q hp 6 (Fin.castLE hle s) (Fin.castLE hle t) =
      xAt p Q hp s t - hatShift p Q hp 6 s t := fun s t => by
    simp only [condensed]
    rw [if_neg (not_or.mpr ⟨hfree _ (by simp), hfree _ (by simp)⟩), if_pos (by simp), ← xAt_fin]
    simp
  have hnot : ∀ k : Fin (3 * p + 1), (∀ t, Fin.castLE hle t ≠ k) → 4 ≤ (k : ℕ) :=
    fun k hk => by
      by_contra h
      exact hk ⟨k, by omega⟩ (Fin.ext (by simp))
  have hrow : ∀ (s : Fin 4) (k : Fin (3 * p + 1)), (∀ t, Fin.castLE hle t ≠ k) →
      ((condensed p Q hp 6).map ((↑) : ℚ → ℝ)) (Fin.castLE hle s) k = 0 := fun s k hk => by
    rw [map_apply, hzero _ _ (Or.inr (hnot k hk)), Rat.cast_zero]
  obtain ⟨n0, p0, z0⟩ := peel ((condensed p Q hp 6).map ((↑) : ℚ → ℝ)) 0
    ((condensed_symm Q hp 6).map _) (Fin.castLE hle) (Fin.castLE_injective hle) (by norm_num)
    (fun i => (hatDiag p Q hp i : ℝ)) (fun i => (hatOff p Q hp i : ℝ))
    (fun s t => by
      rw [map_apply, hhatE]
      simp only [tridiag]
      have hs := s.2
      have ht := t.2
      split_ifs with e1 e2 e3
      · rw [hatDiag, if_pos hs, e1]
      · rw [hatOff, if_pos (by omega), e2]
      · rw [hatOff, if_pos (by omega), e3, xAt_symm p Q hp (t + 1), hatShift_symm Q hp 6 (t + 1)]
      · rw [xAt_hats_zero p Q hp hs ht (by omega), hatShift, sum_eq_zero, sub_zero, Rat.cast_zero]
        intro c hc
        have hc6 := mem_range.mp hc
        by_cases hs' : (s : ℕ) ≠ c / 2 ∧ (s : ℕ) ≠ c / 2 + 1
        · rw [root_hat_zero Q hp h3 hc6 s hs hs']
          ring
        · rw [root_hat_zero Q hp h3 hc6 t ht (by omega)]
          ring)
    (fun s _ k hk => hrow s k hk)
    (fun i hi => by exact_mod_cast hhat i hi) (Or.inr fun k hk => hrow _ k hk)
    (fun k l => by
      rw [Matrix.zero_apply]
      split_ifs with h
      · rfl
      · have hk := hnot k fun t ht => h (Or.inl ⟨t, ht⟩)
        simp only [map_apply]
        rw [hzero k l (Or.inl hk), hzero _ k (Or.inr hk)]
        simp)
  have h0 : (0 : Matrix (Fin (3 * p + 1)) (Fin (3 * p + 1)) ℝ).toQuadraticForm' = 0 := by
    ext x
    simp [matrixForm_apply]
  obtain ⟨s1, s2, s3⟩ := sig_zeroForm (3 * p + 1)
  have hn : (if cont (fun i => (hatDiag p Q hp i : ℝ)) (fun i => (hatOff p Q hp i : ℝ)) 4 = 0
      then 1 else 0) = chainNull p Q hp := by
    rw [c1]
    by_cases h : cont (hatDiag p Q hp) (hatOff p Q hp) 4 = 0 <;> simp [chainNull, h]
  rw [h0, s2, c2, add_zero] at n0
  rw [h0, s1, c2, hn, add_zero] at p0
  rw [h0, s3, hn] at z0
  exact ⟨n0, p0, z0⟩

end Condense

theorem chainLength_sum (p : ℕ) (hp : 0 < p) : ∑ c ∈ range 6, chainLength p c = 3 * (p - 1) := by
  simp only [sum_range_succ, sum_range_zero, chainLength]
  omega

/-- For `3 ≤ p`, if every bubble chain has a nonzero last continuant and `hatOff i ≠ 0` for
`i < 3`, then the form of `xForm p Q hp` cast to `ℝ` has
`sigNeg = chainNeg p Q hp`, a radical of dimension `chainNull p Q hp`, and
`sigPos + chainNeg + chainNull = 3 p + 1`. -/
theorem xForm_continuants (p Q : ℕ) (hp : 0 < p) (h3 : 3 ≤ p)
    (hcont : ∀ c < 6, cont (chainDiag p Q hp c) (chainOff p Q hp c) (chainLength p c) ≠ 0)
    (hhat : ∀ i < 3, hatOff p Q hp i ≠ 0) :
    sigNeg (xReal p Q hp).toQuadraticForm' = chainNeg p Q hp ∧
      finrank ℝ (xReal p Q hp).toQuadraticForm'.radical = chainNull p Q hp ∧
      sigPos (xReal p Q hp).toQuadraticForm' + chainNeg p Q hp + chainNull p Q hp =
        3 * p + 1 := by
  have h0 : condensedForm p Q hp 0 = (xReal p Q hp).toQuadraticForm' := by
    rw [condensedForm, condensed_zero]
    rfl
  obtain ⟨a1, a2, a3⟩ := condense_bubbles Q hp h3 hcont 6 le_rfl
  obtain ⟨b1, b2, b3⟩ := peel_hats Q hp h3 fun i hi => hhat i (by omega)
  have hl := chainLength_sum p hp
  rw [h0] at a1 a2 a3
  unfold chainNeg
  refine ⟨by omega, by omega, by omega⟩

end

end OneDim

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
