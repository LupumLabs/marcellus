import Navier.SteadyInverseFixture

/-!
# Sparse columns of the cutoff-two cyclic-sine Fourier Jacobian

The sparse ordering is diagonal first, then cyclic components, negative before positive
shift, then output component. Geometric support is established before comparing the
individual coefficients.
-/

namespace Navier.FourierStencil

open SteadyInverseFixture

set_option autoImplicit false

def modeAtWave (k : Wave) : Option Mode :=
  if (∀ i, -2 ≤ k i ∧ k i ≤ 2) ∧ k ≠ 0 then
    let cubeIndex := ((k 0 + 2) * 25 + (k 1 + 2) * 5 + (k 2 + 2)).toNat
    let ordinal := if cubeIndex > 62 then cubeIndex - 1 else cubeIndex
    if h : ordinal < 124 then some ⟨ordinal, h⟩ else none
  else none

theorem modeAtWave_wave : ∀ k : Mode, modeAtWave (wave k) = some k := by decide

theorem cube_ne_middle (w : Wave) (bound : ∀ i, -2 ≤ w i ∧ w i ≤ 2) (nz : w ≠ 0) :
    ((w 0 + 2) * 25 + (w 1 + 2) * 5 + (w 2 + 2)).toNat ≠ 62 := by
  intro h
  have hx := bound 0
  have hy := bound 1
  have hz := bound 2
  apply nz
  funext i
  fin_cases i <;> simp <;> omega

/-- A successful lookup recovers all three coordinates of the original wave. -/
theorem wave_of_modeAtWave {w : Wave} {k : Mode} (h : modeAtWave w = some k) : wave k = w := by
  simp only [modeAtWave] at h
  split at h
  · rename_i guard
    have mid := cube_ne_middle w guard.1 guard.2
    have hx := guard.1 0
    have hy := guard.1 1
    have hz := guard.1 2
    have ord : (if k.val < 62 then k.val else k.val + 1) =
        ((w 0 + 2) * 25 + (w 1 + 2) * 5 + (w 2 + 2)).toNat := by
      split_ifs at h <;> try contradiction
      all_goals
        rw [← Option.some.inj h]
        dsimp only
        split <;> omega
    funext i
    simp only [wave, ord]
    set cube := ((w 0 + 2) * 25 + (w 1 + 2) * 5 + (w 2 + 2)).toNat
    fin_cases i
    · change ((cube / 25 % 5 : ℕ) : ℤ) - 2 = w 0
      omega
    · change ((cube / 5 % 5 : ℕ) : ℤ) - 2 = w 1
      omega
    · change ((cube / 1 % 5 : ℕ) : ℤ) - 2 = w 2
      omega
  · contradiction

private theorem shift_nonzero : ∀ (c : Fin 3) (positive : Bool), shift c positive ≠ 0 := by decide

private theorem shifts_agree : ∀ (c d : Fin 3) (p q : Bool),
    shift c p = shift d q → c = d ∧ p = q := by decide

private theorem not_self (k : Mode) (c : Fin 3) (p : Bool) :
    wave k ≠ wave k + shift c p := by
  intro h
  exact shift_nonzero c p (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem block_diagonal (k : Mode) :
    jacobianBlockNumerator k k = (259200 * modeWeight k) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  simp [jacobianBlockNumerator, shift_nonzero]

/-- At most one signed shift reaches a given output, so no blocks need merging. -/
theorem block_shift {out k : Mode} {c : Fin 3} {p : Bool}
    (h : wave out = wave k + shift c p) :
    jacobianBlockNumerator out k =
      integerLeray out * (integerCoupling k c p * integerLeray k) := by
  have ne : out ≠ k := by rintro rfl; exact not_self _ _ _ h
  have unique (d : Fin 3) (q : Bool) (other : wave out = wave k + shift d q) :
      d = c ∧ q = p := shifts_agree _ _ _ _ (add_left_cancel (other.symm.trans h))
  rw [jacobianBlockNumerator, if_neg ne, zero_add, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _), if_pos h, Matrix.mul_assoc]
    intro q _ different
    exact if_neg (fun other => different (unique c q other).2)
  · intro d _ different
    have absent (q : Bool) : wave out ≠ wave k + shift d q :=
      fun other => different (unique d q other).1
    simp [absent]

def shiftRows (k : Mode) (c : Fin 3) (positive : Bool) : List (Fin 372) :=
  match modeAtWave (wave k + shift c positive) with
  | none => []
  | some out => (List.finRange 3).map fun i => coordinateIndex (out, i)

def directions : List (Fin 3 × Bool) :=
  (List.finRange 3).flatMap fun c => [(c, false), (c, true)]

def candidateRows (j : Fin 372) : List (Fin 372) :=
  j :: directions.flatMap (fun d => shiftRows (coordinateAt j).1 d.1 d.2)

def coefficient (i j : Fin 372) : ℤ :=
  jacobianNumerator (coordinateAt i) (coordinateAt j)

def entries (j : Fin 372) : List (Fin 372 × ℤ) :=
  (candidateRows j).filterMap fun i =>
    let value := coefficient i j
    if value = 0 then none else some (i, value)

private theorem mem_candidateRows_of_shift {i j : Fin 372} {c : Fin 3} {positive : Bool}
    (h : wave (coordinateAt i).1 = wave (coordinateAt j).1 + shift c positive) :
    i ∈ candidateRows j := by
  have hf : modeAtWave (wave (coordinateAt j).1 + shift c positive) =
      some (coordinateAt i).1 := by rw [← h, modeAtWave_wave]
  apply List.mem_cons.mpr
  apply Or.inr
  apply List.mem_flatMap.mpr
  have allDirections : ∀ d : Fin 3 × Bool, d ∈ directions := by decide
  refine ⟨(c, positive), allDirections _, ?_⟩
  simp only [shiftRows, hf]
  exact List.mem_map.mpr ⟨(coordinateAt i).2, List.mem_finRange _, coordinateIndex_at i⟩

theorem coefficient_eq_zero_of_not_mem {i j : Fin 372} (h : i ∉ candidateRows j) :
    coefficient i j = 0 := by
  have hne : i ≠ j := fun hij => h (hij ▸ List.mem_cons_self)
  have hs (c : Fin 3) (positive : Bool) :
      wave (coordinateAt i).1 ≠ wave (coordinateAt j).1 + shift c positive :=
    fun hh => h (mem_candidateRows_of_shift hh)
  simp only [coefficient, jacobianNumerator, jacobianBlockNumerator]
  simp only [hs, if_false, Finset.sum_const_zero, add_zero]
  split_ifs with hmode
  · have hcomp : (coordinateAt i).2 ≠ (coordinateAt j).2 := by
      intro hc
      exact hne (by simpa using congrArg coordinateIndex (Prod.ext hmode hc))
    simp [hcomp]
  · rfl

theorem mem_entries {i j : Fin 372} {value : ℤ} :
    (i, value) ∈ entries j ↔ coefficient i j = value ∧ value ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp h
    dsimp only at hk
    split at hk
    · contradiction
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
      exact ⟨rfl, ‹_›⟩
  · rintro ⟨rfl, hne⟩
    have hi : i ∈ candidateRows j := by
      by_contra h
      exact hne (coefficient_eq_zero_of_not_mem h)
    exact List.mem_filterMap.mpr ⟨i, hi, by simp [hne]⟩

private theorem shiftRows_wave {k : Mode} {c : Fin 3} {p : Bool} {i : Fin 372}
    (h : i ∈ shiftRows k c p) : wave (coordinateAt i).1 = wave k + shift c p := by
  unfold shiftRows at h
  split at h
  · contradiction
  · rename_i out ok
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    rw [coordinateAt_index]
    exact wave_of_modeAtWave ok

private theorem candidateRows_nodup (j : Fin 372) : (candidateRows j).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp h
    exact not_self _ _ _ (shiftRows_wave hd)
  · intro d _
    unfold shiftRows
    split
    · exact List.nodup_nil
    · apply List.Nodup.map _ (List.nodup_finRange 3)
      intro a b eq
      simpa using congrArg coordinateAt eq
  · apply (show directions.Nodup by decide).pairwise_of_forall_ne
    intro d _ e _ ne
    apply List.disjoint_left.mpr
    intro i hd he
    have same := add_left_cancel ((shiftRows_wave hd).symm.trans (shiftRows_wave he))
    exact ne (Prod.ext (shifts_agree _ _ _ _ same).1 (shifts_agree _ _ _ _ same).2)

theorem entries_rows_nodup (j : Fin 372) : ((entries j).map Prod.fst).Nodup := by
  unfold entries
  rw [List.map_filterMap]
  apply List.Nodup.filterMap _ (candidateRows_nodup j)
  intro a b row ha hb
  change Option.map Prod.fst (if coefficient a j = 0 then none else some (a, coefficient a j)) =
    some row at ha
  change Option.map Prod.fst (if coefficient b j = 0 then none else some (b, coefficient b j)) =
    some row at hb
  split at ha <;> split at hb <;> simp_all

/-- The sign occurs twice in the rank-one term, so only the transport term retains it. -/
def convectionEntry (k : Mode) (c : Fin 3) (p : Bool) (i j : Fin 3) : ℤ :=
  sineSign p * wave k c * integerLeray k i j +
    (if i = c then integerLeray k (c + 2) j else 0)

theorem coupling_entry (k : Mode) (c : Fin 3) (p : Bool) (i j : Fin 3) :
    (integerCoupling k c p * integerLeray k) i j = convectionEntry k c p i j := by
  unfold convectionEntry
  by_cases h : i = c <;> cases p <;>
    simp [Matrix.mul_apply, integerCoupling, shift, sineSign, h, mul_add, add_mul, mul_ite,
      ite_mul, Finset.sum_add_distrib]

def projectedEntry (out k : Mode) (c : Fin 3) (p : Bool) (i j : Fin 3) : ℤ :=
  ∑ a, integerLeray out i a * convectionEntry k c p a j

theorem projectedEntry_eq {out k : Mode} {c : Fin 3} {p : Bool}
    (h : wave out = wave k + shift c p) (i j : Fin 3) :
    projectedEntry out k c p i j = jacobianBlockNumerator out k i j := by
  rw [block_shift h, Matrix.mul_apply]
  simp only [projectedEntry, coupling_entry]

/-- A shift contributes its surviving components in ascending row order. -/
def shiftEntries (j : Fin 372) (c : Fin 3) (p : Bool) : List (Fin 372 × ℤ) :=
  let k := (coordinateAt j).1
  match modeAtWave (wave k + shift c p) with
  | none => []
  | some out =>
    (List.finRange 3).filterMap fun i =>
      let value := projectedEntry out k c p i (coordinateAt j).2
      if value = 0 then none else some (coordinateIndex (out, i), value)

def diagonal (j : Fin 372) : Fin 372 × ℤ :=
  (j, 259200 * modeWeight (coordinateAt j).1)

/-- Generate at most nineteen entries without a dense search for the support. -/
def generate (j : Fin 372) : List (Fin 372 × ℤ) :=
  diagonal j :: directions.flatMap fun d => shiftEntries j d.1 d.2

theorem shiftEntries_length (j : Fin 372) (c : Fin 3) (p : Bool) :
    (shiftEntries j c p).length ≤ 3 := by
  unfold shiftEntries
  dsimp only
  split
  · exact Nat.zero_le _
  · exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

theorem generate_length (j : Fin 372) : (generate j).length ≤ 19 := by
  have bound (ds : List (Fin 3 × Bool)) :
      (ds.flatMap fun d => shiftEntries j d.1 d.2).length ≤ 3 * ds.length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := shiftEntries_length j d.1 d.2
      omega
  exact Nat.succ_le_succ (bound directions)

/-- The six-block generator refines support filtering, including order and zero removal. -/
theorem generate_eq_entries (j : Fin 372) : generate j = entries j := by
  have diag : coefficient j j = 259200 * modeWeight (coordinateAt j).1 := by
    simp [coefficient, jacobianNumerator, block_diagonal]
  unfold generate entries candidateRows
  rw [List.filterMap_cons_some (b := diagonal j) (by simp [diag, diagonal, (modeWeight_pos _).ne'])]
  congr 1
  rw [List.filterMap_flatMap]
  apply List.flatMap_congr
  rintro ⟨c, p⟩ _
  simp only [shiftEntries, shiftRows]
  split
  · rfl
  · rename_i out ok
    rw [List.filterMap_map]
    apply List.filterMap_congr
    intro i _
    simp only [Function.comp_apply, coefficient, coordinateAt_index, jacobianNumerator,
      projectedEntry_eq (wave_of_modeAtWave ok)]

end Navier.FourierStencil
