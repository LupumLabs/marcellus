import Max.Arithmetic.DyadicDepth
import Max.Arithmetic.DyadicEvaluation
import Max.Heat.TerminalDualExistence

/-! A guarded pass of column exchanges decides the interpolation threshold.
On failure the returned tuple attains minimum depth. A surviving guard
certifies divisibility and may have finite depth even on a singular grid. -/

namespace Max.Arithmetic.DyadicExchange

open Matrix TerminalDenominator

set_option autoImplicit false

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {v u r : Fin n → ℤ} {d m : ℕ}

private lemma cramer_lift (h : A *ᵥ u = (d : ℤ) • v) (i : Fin n) :
    A.det * u i = (d : ℤ) * A.cramer v i := by
  have e := congrArg (fun x => A.adjugate *ᵥ x) h
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul,
    ← cramer_eq_adjugate_mulVec] at e
  exact congrFun e i

private lemma primitive (h : Certificate A v d m u r) (he : Even d) :
    ∃ i, Odd (u i) := by
  by_contra! hn
  have hu : ∀ i, (2 : ℤ) ∣ u i := fun i =>
    even_iff_two_dvd.mp (by simpa only [← Int.not_even_iff_odd, not_not] using hn i)
  choose w hw using hu
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp he
  have e := h.primal
  rw [show u = (2 : ℤ) • w from funext hw, mulVec_smul, hk, Nat.cast_mul,
    Nat.cast_ofNat, ← smul_smul] at e
  have hpos := h.positive
  have ht := h.least (k := k) (by omega)
    (smul_right_injective _ (by decide : (2 : ℤ) ≠ 0) e)
  omega

/-- The exact dyadic gain from the best single exchange with this drive.
If the denominator is even, a slot with odd primal numerator attains the gain. -/
theorem exchange_gain (h : Certificate A v d m u r) :
    (∀ i, depth A.det ≤ depth (d : ℤ) + depth (A.updateCol i v).det) ∧
    (Even d → ∃ i, depth A.det = depth (d : ℤ) + depth (A.updateCol i v).det) := by
  have e (i) : depth A.det + depth (u i) =
      depth (d : ℤ) + depth (A.updateCol i v).det := by
    rw [← depth_mul, cramer_lift h.primal, cramer_apply, depth_mul]
  refine ⟨fun i => (le_self_add.trans (e i).le), fun he => ?_⟩
  obtain ⟨i, hi⟩ := primitive h he
  exact ⟨i, by simpa only [(depth_zero_iff _).mpr hi, add_zero] using e i⟩

theorem odd_iff_no_improvement (ha : A.det ≠ 0) (h : Certificate A v d m u r) :
    Odd d ↔ ∀ i, depth A.det ≤ depth (A.updateCol i v).det := by
  constructor
  · intro ho i
    have hd := (depth_zero_iff _).mpr ((Int.odd_coe_nat _).mpr ho)
    simpa only [hd, zero_add] using (exchange_gain h).1 i
  intro hi
  by_contra hn
  obtain ⟨i, he⟩ := (exchange_gain h).2 (by simpa [← Nat.not_even_iff_odd] using hn)
  have hz : depth (d : ℤ) + depth A.det ≤ 0 + depth A.det := by
    rw [zero_add]
    exact (add_le_add_right (hi i) _).trans he.ge
  exact hn ((Int.odd_coe_nat _).mp ((depth_zero_iff _).mp
    (le_bot_iff.mp ((ENat.add_le_add_iff_right (finite_depth.mpr ha)).mp hz))))

/-- No improving single exchange with any column of B implies that the entire
matrix B cannot improve the depth. The columns may have different odd scales. -/
theorem local_to_global (ha : A.det ≠ 0) (B : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ j i, depth A.det ≤ depth (A.updateCol i (B.col j)).det) :
    depth A.det ≤ depth B.det := by
  have lift (j : Fin n) :
      ∃ (k : ℤ) (w : Fin n → ℤ), Odd k ∧ A *ᵥ w = k • B.col j := by
    obtain ⟨w, s, hc, _⟩ := exists_certificate_of_det_ne_zero (B.col j) ha
    exact ⟨_, w, (Int.odd_coe_nat _).mpr ((odd_iff_no_improvement ha hc).mpr (h j)), hc.primal⟩
  choose k w hk hw using lift
  have e : A * (Matrix.of w)ᵀ = Matrix.of fun i j => k j * B i j := by
    ext i j
    exact congrFun (hw j) i
  have ho (s : Finset (Fin n)) : Odd (∏ j ∈ s, k j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.prod_insert hj]; exact (hk j).mul ih
  have hd : A.det ∣ (∏ j, k j) * B.det := by
    rw [← det_mul_row, ← e, det_mul]
    exact dvd_mul_right _ _
  have hl : depth A.det ≤ depth ((∏ j, k j) * B.det) :=
    depth_le_iff.mpr fun _ hq => hq.trans hd
  rwa [depth_mul, (depth_zero_iff _).mpr (ho _), zero_add] at hl

/-- A slot is settled if no generator improves it. -/
def Settled (C : List (Fin n → ℤ)) (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) : Prop :=
  ∀ v ∈ C, depth A.det ≤ depth (A.updateCol j v).det

lemma cramer_swap (A : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ)
    {i j : Fin n} (hne : j ≠ i) :
    A.det * (A.updateCol i w).cramer v j =
      (A.updateCol i w).det * A.cramer v j - A.cramer w j * (A.updateCol i w).cramer v i := by
  have e := congrArg (fun x => A.adjugate *ᵥ x) ((A.updateCol i w).mulVec_cramer v)
  rw [mulVec_mulVec, mul_updateCol, adjugate_mul, mulVec_smul,
    ← cramer_eq_adjugate_mulVec, ← cramer_eq_adjugate_mulVec] at e
  have row : ((A.det • (1 : Matrix (Fin n) (Fin n) ℤ)).updateCol i (A.cramer w)) j =
      Pi.single j A.det + Pi.single i (A.cramer w j) := by
    funext k
    by_cases hk : k = i
    · simp [hk, Ne.symm hne]
    rw [updateCol_ne hk, Matrix.smul_apply]
    by_cases hj : k = j
    · subst k; simp [hne]
    simp [hk, hj, Ne.symm hj, one_apply]
  have he := congrFun e j
  change _ ⬝ᵥ _ = _ * _ at he
  rw [row, add_dotProduct, single_dotProduct, single_dotProduct] at he
  exact eq_sub_of_add_eq he

/-- A best replacement keeps every previously settled slot settled. -/
theorem settled_exchange {C : List (Fin n → ℤ)} {i j : Fin n} {w : Fin n → ℤ}
    (ha : A.det ≠ 0) (hw : w ∈ C) (hi : Settled C (A.updateCol i w) i)
    (hj : Settled C A j) : Settled C (A.updateCol i w) j := by
  by_cases hne : j = i
  · exact hne.symm ▸ hi
  intro x hx
  apply (ENat.add_le_add_iff_left (finite_depth.mpr ha)).mp
  rw [← cramer_apply (A.updateCol i w) x j,
    ← depth_mul A.det ((A.updateCol i w).cramer x j), cramer_swap A x w hne]
  apply le_trans _ (depth_sub _ _)
  rw [depth_mul, depth_mul, cramer_apply, cramer_apply, cramer_apply]
  exact le_min (by rw [add_comm]; exact add_le_add_right (hj x hx) _)
    (add_le_add (hj w hw) (hi x hx))

def pick (C : List (Fin n → ℤ)) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :=
  ((A.col i :: C).argmin fun x => depth (A.updateCol i x).det).getD (A.col i)

private lemma pick_mem (C : List (Fin n → ℤ)) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    pick C A i ∈ (A.col i :: C).argmin (fun x => depth (A.updateCol i x).det) := by
  unfold pick
  cases h : (A.col i :: C).argmin (fun x => depth (A.updateCol i x).det) with
  | none => exact False.elim (List.cons_ne_nil _ _ (List.argmin_eq_none.mp h))
  | some x => rfl

/-- Search the incumbent first, keeping it on ties. -/
def pivot (C : List (Fin n → ℤ)) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :=
  A.updateCol i (pick C A i)

private lemma pivot_spec (C : List (Fin n → ℤ)) (ha : A.det ≠ 0) (i : Fin n) :
    depth (pivot C A i).det ≤ depth A.det ∧
    (∀ j, j = i ∨ Settled C A j → Settled C (pivot C A i) j) ∧
    (∀ j, (pivot C A i).col j = A.col j ∨ (pivot C A i).col j ∈ C) := by
  have hp := pick_mem C A i
  have hm := List.mem_cons.mp (List.argmin_mem hp)
  have hs : Settled C (pivot C A i) i := by
    intro x hx
    rw [pivot, updateCol_idem]
    exact List.le_of_mem_argmin (f := fun y => depth (A.updateCol i y).det)
      (List.mem_cons_of_mem _ hx) hp
  refine ⟨?_, ?_, ?_⟩
  · have he : A.updateCol i (A.col i) = A := updateCol_eq_self A i
    have hu := List.le_of_mem_argmin List.mem_cons_self hp
    rwa [he] at hu
  · rintro j (rfl | hj)
    · exact hs
    rcases hm with h | h
    · rwa [pivot, h, show A.updateCol i (A.col i) = A from updateCol_eq_self A i]
    exact settled_exchange ha h hs hj
  · intro j
    by_cases he : j = i
    · subst j
      rwa [show (pivot C A i).col i = pick C A i by funext a; simp [pivot]]
    exact Or.inl (funext fun _ => updateCol_ne he)

/-- A single pass in the supplied order. -/
def sweep (C : List (Fin n → ℤ)) (A : Matrix (Fin n) (Fin n) ℤ) (order : List (Fin n)) :=
  order.foldl (pivot C) A

theorem sweep_spec (C : List (Fin n → ℤ)) (ha : A.det ≠ 0) (order : List (Fin n)) :
    let B := sweep C A order
    B.det ≠ 0 ∧ depth B.det ≤ depth A.det ∧
    (∀ j, j ∈ order ∨ Settled C A j → Settled C B j) ∧
    (∀ j, B.col j = A.col j ∨ B.col j ∈ C) := by
  induction order generalizing A with
  | nil => simp [sweep, ha]
  | cons i rest ih =>
    obtain ⟨hle, hs, hc⟩ := pivot_spec C ha i
    have hp := finite_depth.mp (ne_of_lt (lt_of_le_of_lt hle
      (lt_top_iff_ne_top.mpr (finite_depth.mpr ha))))
    obtain ⟨hne, hl, hh, hm⟩ := ih hp
    refine ⟨hne, hl.trans hle, ?_, ?_⟩
    · intro j h
      apply hh
      rw [List.mem_cons] at h
      rcases h with ((h | h) | h)
      · exact Or.inr (hs j (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (hs j (Or.inr h))
    · intro j
      rcases hm j with h | h
      · change (sweep C (pivot C A i) rest).col j = A.col j ∨
          (sweep C (pivot C A i) rest).col j ∈ C
        rw [h]
        exact hc j
      · exact Or.inr h

/-- Any order visiting every slot works. If the seed itself uses generators,
the output is a generator tuple attaining the global minimum. -/
theorem sweep_minimum (C : List (Fin n → ℤ)) (ha : A.det ≠ 0)
    {order : List (Fin n)} (ho : ∀ i, i ∈ order) (B : Matrix (Fin n) (Fin n) ℤ)
    (hb : ∀ j, B.col j ∈ C) : depth (sweep C A order).det ≤ depth B.det := by
  obtain ⟨hne, _, hs, _⟩ := sweep_spec C ha order
  exact local_to_global hne B fun j i => hs i (Or.inl (ho i)) _ (hb j)

/-- The artificial seed permits testing a threshold even in a singular family. -/
def guardMatrix (n T : ℕ) : Matrix (Fin n) (Fin n) ℤ := ((2 : ℤ) ^ T) • 1

lemma guard_nonzero (n T : ℕ) : (guardMatrix n T).det ≠ 0 := by
  rw [guardMatrix, det_smul, det_one]
  positivity

/-- Below the threshold every output column comes from the input list.
A surviving guard alone would force the threshold. -/
theorem sweep_witness (C : List (Fin n → ℤ)) (T : ℕ) (order : List (Fin n))
    (h : ¬(2 : ℤ) ^ T ∣ (sweep C (guardMatrix n T) order).det) :
    ∀ j, (sweep C (guardMatrix n T) order).col j ∈ C := by
  let B := sweep C (guardMatrix n T) order
  intro j
  rcases (sweep_spec C (guard_nonzero n T) order).2.2.2 j with he | he
  · apply False.elim ∘ h
    have eq : B.updateCol j (B.col j) = B := updateCol_eq_self B j
    change B.col j = ((2 : ℤ) ^ T) • (1 : Matrix (Fin n) (Fin n) ℤ).col j at he
    change (2 : ℤ) ^ T ∣ B.det
    rw [he] at eq
    rw [← eq, det_updateCol_smul]
    exact dvd_mul_right _ _
  · exact he

open InterpolationJetRank DyadicEvaluation

variable {K L : ℕ}

/-- All generators of one common slope class, including repeated columns. -/
def box (g U : ℤ) (rows : Fin n → Row K L) : List (Fin n → ℤ) :=
  (List.finRange (K * L)).flatMap fun x =>
    (List.finRange K).flatMap fun y =>
      (List.finRange L).map fun z i => entry g U x y z (rows i)

private lemma mem_box_iff (g U : ℤ) (rows : Fin n → Row K L) (w : Fin n → ℤ) :
    w ∈ box g U rows ↔ ∃ (x : Fin (K * L)) (y : Fin K) (z : Fin L),
      (fun i => entry g U x y z (rows i)) = w := by
  simp [box]

/-- A single settled slot controls the entire infinite grid. -/
theorem settled_grid {g U : ℤ} {rows : Fin n → Row K L} {i : Fin n}
    (hs : Settled (box g U rows) A i) (x y z : ℕ) :
    depth A.det ≤ depth (A.updateCol i (fun j => entry g U x y z (rows j))).det := by
  apply depth_le_iff.mpr
  intro k hk
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  apply dvd_of_box g U rows (A.adjugate i) _ _ x y z
  intro a b c
  have h := depth_le_iff.mp (hs _ ((mem_box_iff g U rows _).mpr ⟨a, b, c, rfl⟩)) k hk
  rw [← cramer_apply, cramer_eq_adjugate_mulVec] at h
  exact h

/-- Start at a scaled identity and visit each slot once. -/
def search (g U : ℤ) (rows : Fin n → Row K L) (T : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  sweep (box g U rows) (guardMatrix n T) (List.finRange n)

/-- The output bounds every natural evaluation, even if it contains guards. -/
theorem search_lower (g U : ℤ) (rows : Fin n → Row K L) (T : ℕ) (x y z : Fin n → ℕ) :
    depth (search g U rows T).det ≤
      depth (Matrix.of fun i j => entry g U (x j) (y j) (z j) (rows i)).det := by
  obtain ⟨hne, _, hs, _⟩ := sweep_spec (box g U rows) (guard_nonzero n T) (List.finRange n)
  apply local_to_global hne
  intro j i
  exact settled_grid (hs i (Or.inl (by simp))) (x j) (y j) (z j)

/-- A failed test returns the actual matrix of an optimal raw tuple in the box. -/
theorem search_witness {g U : ℤ} {rows : Fin n → Row K L} {T : ℕ}
    (h : ¬(2 : ℤ) ^ T ∣ (search g U rows T).det) :
    ∃ (x : Fin n → Fin (K * L)) (y : Fin n → Fin K) (z : Fin n → Fin L),
      search g U rows T = Matrix.of fun i j => entry g U (x j) (y j) (z j) (rows i) := by
  have hw := sweep_witness (box g U rows) T (List.finRange n) h
  choose x y z hxyz using fun j => (mem_box_iff g U rows _).mp (hw j)
  exact ⟨x, y, z, Matrix.ext_col fun j => (hxyz j).symm⟩

/-- One guarded sweep decides universal divisibility for a fixed class.
There is no rank or distinctness assumption on the rows or the generators. -/
theorem search_iff (g U : ℤ) (rows : Fin n → Row K L) (T : ℕ) :
    (2 : ℤ) ^ T ∣ (search g U rows T).det ↔
    ∀ x y z : Fin n → ℕ, (2 : ℤ) ^ T ∣
      (Matrix.of fun i j => entry g U (x j) (y j) (z j) (rows i)).det := by
  constructor
  · exact fun h x y z => depth_le_iff.mp (search_lower g U rows T x y z) T h
  intro h
  by_contra hn
  obtain ⟨x, y, z, he⟩ := search_witness hn
  rw [he] at hn
  exact hn (h (fun j => x j) (fun j => y j) (fun j => z j))

private lemma at_depth (d : ℤ) (e : ℕ) (h : (2 : ℤ) ^ e ∣ d)
    (hn : ¬(2 : ℤ) ^ (e + 1) ∣ d) : depth d = e := by
  rw [depth_eq, emultiplicity_eq_of_dvd_of_not_dvd h hn]

/-- Strict improvement at every slot can still miss the minimum. For K = 1,
L = 3 and fixed bases 9 and 33 all points lie in the raw box. The three
exchanges reach depth 11 while the unperturbed triple has depth 10. -/
theorem improving_is_insufficient :
    let v := fun (x z : ℕ) (i : Fin 3) =>
      entry 9 33 x 0 z (row (K := 1) (L := 3) 0 0 i ⟨by decide, i.isLt⟩)
    let A := Matrix.of fun i j : Fin 3 => ![v 0 1, v 0 0, v 0 2] j i
    let B := A.updateCol 0 (v 2 0)
    let C := B.updateCol 1 (v 2 1)
    let D := C.updateCol 2 (v 1 0)
    let E := Matrix.of fun i j : Fin 3 => v j 0 i
    depth A.det = 16 ∧ depth B.det = 14 ∧ depth C.det = 13 ∧ depth D.det = 11 ∧
      depth E.det = 10 := by
  dsimp only
  simp only [det_fin_three]
  exact ⟨at_depth _ 16 (by decide +kernel) (by decide +kernel),
    at_depth _ 14 (by decide +kernel) (by decide +kernel),
    at_depth _ 13 (by decide +kernel) (by decide +kernel),
    at_depth _ 11 (by decide +kernel) (by decide +kernel),
    at_depth _ 10 (by decide +kernel) (by decide +kernel)⟩

end Max.Arithmetic.DyadicExchange
