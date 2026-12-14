import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.ChainSignature

/-! Continuants, sign variations and the signature of an attached chain (`chain_signature`). -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

open Finset Matrix QuadraticMap Module

/-! ### Continuants -/

section Continuants

variable {K : Type*} [CommRing K] (a e : ℕ → K)

/-- Consecutive continuants `(cont a e k, cont a e (k+1))`, one product step each. -/
noncomputable def contPair : ℕ → K × K
  | 0 => (1, a 0)
  | k + 1 => match contPair k with
    | (x, y) => (y, a (k + 1) * y - e k ^ 2 * x)

/-- The continuants of the chain with diagonal `a` and off-diagonal `e`: `cont a e 0 = 1`,
`cont a e 1 = a 0`, `cont a e (k+2) = a (k+1) cont a e (k+1) - e k ^ 2 cont a e k`. -/
def cont (k : ℕ) : K := (contPair a e k).1

theorem cont_zero : cont a e 0 = 1 := rfl

theorem cont_one : cont a e 1 = a 0 := rfl

theorem cont_succ (k : ℕ) : cont a e (k + 1) = (contPair a e k).2 := by
  simp only [cont, contPair]

theorem cont_succ_succ (k : ℕ) :
    cont a e (k + 2) = a (k + 1) * cont a e (k + 1) - e k ^ 2 * cont a e k := by
  rw [cont_succ, cont_succ]
  simp only [cont, contPair]

/-- `(List.range (k+1)).map f = f 0 :: (List.range k).map (fun j => f (j+1))`. -/
theorem range_succ_map {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.range (k + 1)).map f = f 0 :: (List.range k).map (fun j => f (j + 1)) := by
  simp [List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem cont_map {L : Type*} [CommRing L] (f : K →+* L) (k : ℕ) :
    cont (fun i => f (a i)) (fun i => f (e i)) k = f (cont a e k) := by
  have h : ∀ k, cont (fun i => f (a i)) (fun i => f (e i)) k = f (cont a e k) ∧
      cont (fun i => f (a i)) (fun i => f (e i)) (k + 1) = f (cont a e (k + 1)) := by
    intro k
    induction k with
    | zero => simp [cont_zero, cont_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [cont_succ_succ, cont_succ_succ, ih.1, ih.2]
      simp
  exact (h k).1

/-- Weights `w` scale the diagonal by `w i ^ 2` and the off-diagonal by `w i * w (i + 1)`; then
continuant `k` scales by `(∏_{i<k} w i) ^ 2`. -/
theorem cont_weight (w : ℕ → K) (k : ℕ) :
    cont (fun i => w i ^ 2 * a i) (fun i => w i * w (i + 1) * e i) k =
      (∏ i ∈ range k, w i) ^ 2 * cont a e k := by
  have h : ∀ k, cont (fun i => w i ^ 2 * a i) (fun i => w i * w (i + 1) * e i) k =
      (∏ i ∈ range k, w i) ^ 2 * cont a e k ∧
      cont (fun i => w i ^ 2 * a i) (fun i => w i * w (i + 1) * e i) (k + 1) =
        (∏ i ∈ range (k + 1), w i) ^ 2 * cont a e (k + 1) := by
    intro k
    induction k with
    | zero => simp [cont_zero, cont_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [cont_succ_succ, cont_succ_succ, ih.1, ih.2]
      simp only [prod_range_succ]
      ring
  exact (h k).1

/-- A common factor `c` of the diagonal and the off-diagonal scales continuant `k` by `c ^ k`. -/
theorem cont_smul (c : K) (k : ℕ) :
    cont (fun i => c * a i) (fun i => c * e i) k = c ^ k * cont a e k := by
  have h : ∀ k, cont (fun i => c * a i) (fun i => c * e i) k = c ^ k * cont a e k ∧
      cont (fun i => c * a i) (fun i => c * e i) (k + 1) = c ^ (k + 1) * cont a e (k + 1) := by
    intro k
    induction k with
    | zero => simp [cont_zero, cont_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [cont_succ_succ, cont_succ_succ, ih.1, ih.2]
      ring
  exact (h k).1

end Continuants

/-! ### Sign variations -/

section Variations

/-- Sign changes along a list after deleting zeros, from the last nonzero sign `s` (`true` for
negative). -/
noncomputable def signFlips {K : Type*} [LinearOrder K] [Zero K] : Option Bool → List K → ℕ
  | _, [] => 0
  | s, x :: l => if x = 0 then signFlips s l else
      (match s with
        | none => 0
        | some b => if b = decide (x < 0) then 0 else 1) + signFlips (some (decide (x < 0))) l

/-- The number of sign changes of a list after deleting its zeros. -/
def variations {K : Type*} [LinearOrder K] [Zero K] (l : List K) : ℕ := signFlips none l

theorem signFlips_map {K L : Type*} [LinearOrder K] [Zero K] [LinearOrder L] [Zero L]
    (f : K → L) (h0 : ∀ x, f x = 0 ↔ x = 0) (hneg : ∀ x, f x < 0 ↔ x < 0) :
    ∀ (s : Option Bool) (l : List K), signFlips s (l.map f) = signFlips s l
  | _, [] => rfl
  | s, x :: l => by
    simp only [List.map_cons, signFlips, h0, hneg]
    split_ifs
    · exact signFlips_map f h0 hneg s l
    · rw [signFlips_map f h0 hneg]

theorem variations_map {K L : Type*} [LinearOrder K] [Zero K] [LinearOrder L] [Zero L]
    (f : K → L) (h0 : ∀ x, f x = 0 ↔ x = 0) (hneg : ∀ x, f x < 0 ↔ x < 0) (l : List K) :
    variations (l.map f) = variations l :=
  signFlips_map f h0 hneg none l

/-- Lists that agree entrywise in being zero and in being negative have the same sign flips. -/
theorem signFlips_congr {K L : Type*} [LinearOrder K] [Zero K] [LinearOrder L] [Zero L] :
    ∀ (s : Option Bool) (l : List K) (l' : List L),
      List.Forall₂ (fun x y => (x = 0 ↔ y = 0) ∧ (x < 0 ↔ y < 0)) l l' →
        signFlips s l = signFlips s l'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => nomatch h
  | _, _ :: _, [], h => nomatch h
  | s, x :: l, y :: l', List.Forall₂.cons ⟨h0, hn⟩ h => by
    simp only [signFlips, h0, hn]
    split_ifs
    · exact signFlips_congr s l l' h
    · rw [signFlips_congr _ l l' h]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive multipliers leave the sign changes of a sequence unchanged. -/
theorem variations_mul_pos (f g : ℕ → K) (hg : ∀ k, 0 < g k) (r : ℕ) :
    variations ((List.range r).map fun k => g k * f k) = variations ((List.range r).map f) := by
  refine signFlips_congr none _ _ ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun k _ => ⟨by simp [(hg k).ne'], fun h => ?_,
    fun h => mul_neg_of_pos_of_neg (hg k) h⟩
  by_contra h'
  exact absurd h (not_lt.mpr (mul_nonneg (hg k).le (not_lt.mp h')))

theorem signFlips_scale {c : K} (hc : c ≠ 0) : ∀ (s : Option Bool) (l : List K),
    signFlips (s.map (fun b => xor (decide (c < 0)) b)) (l.map (c * ·)) = signFlips s l
  | _, [] => rfl
  | s, x :: l => by
    simp only [List.map_cons, signFlips, mul_eq_zero, hc, false_or]
    by_cases hx : x = 0
    · simp only [hx, if_true]
      exact signFlips_scale hc s l
    · have hneg : decide (c * x < 0) = xor (decide (c < 0)) (decide (x < 0)) := by
        rcases lt_or_gt_of_ne hc with h | h <;> rcases lt_or_gt_of_ne hx with h' | h'
        · simp [h, h', not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos h.le h'.le)]
        · simp [h, not_lt.mpr h'.le, mul_neg_of_neg_of_pos h h']
        · simp [not_lt.mpr h.le, h', mul_neg_of_pos_of_neg h h']
        · simp [not_lt.mpr h.le, not_lt.mpr h'.le, not_lt.mpr (mul_pos h h').le]
      simp only [hx, if_false, hneg]
      have := signFlips_scale hc (some (decide (x < 0))) l
      simp only [Option.map_some] at this
      rw [this]
      congr 1
      rcases s with _ | b
      · rfl
      · cases decide (c < 0) <;> cases b <;> cases decide (x < 0) <;> rfl

theorem variations_scale {c : K} (hc : c ≠ 0) (l : List K) :
    signFlips (some (decide (c < 0))) (l.map (c * ·)) = signFlips (some false) l := by
  have := signFlips_scale hc (some false) l
  simpa using this

end Variations

/-! ### Chains with an attached last coordinate -/

section Chains

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- Coordinate `i` of `x : Fin r → ℝ`, zero for `i ≥ r`. -/
def coord {r : ℕ} (x : Fin r → ℝ) (i : ℕ) : ℝ := if h : i < r then x ⟨i, h⟩ else 0

/-- `coord · i` as a linear functional. -/
def coordL (r i : ℕ) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun x := coord x i
  map_add' x y := by
    unfold coord
    split_ifs <;> simp
  map_smul' c x := by
    unfold coord
    split_ifs <;> simp

theorem coordL_apply (r i : ℕ) (x : Fin r → ℝ) : coordL r i x = coord x i := rfl

theorem coord_cons_zero {r : ℕ} (t : ℝ) (y : Fin r → ℝ) :
    coord (Fin.cons t y : Fin (r + 1) → ℝ) 0 = t := by
  simp [coord]

theorem coord_cons_succ {r : ℕ} (t : ℝ) (y : Fin r → ℝ) (i : ℕ) :
    coord (Fin.cons t y : Fin (r + 1) → ℝ) (i + 1) = coord y i := by
  unfold coord
  by_cases h : i < r
  · rw [dif_pos (by omega), dif_pos h]
    exact Fin.cons_succ (α := fun _ => ℝ) t y ⟨i, h⟩
  · rw [dif_neg (by omega), dif_neg h]

theorem coord_empty (x : Fin 0 → ℝ) (i : ℕ) : coord x i = 0 := by
  simp [coord]

/-- The value `∑_{i<r} (a i x_i² + 2 e i x_i x_(i+1))` of the chain with diagonal `a` and
off-diagonal `e`, coordinates beyond `r` read as zero. -/
def chainValue (r : ℕ) (a e : ℕ → ℝ) (x : Fin r → ℝ) : ℝ :=
  ∑ i ∈ range r, (a i * coord x i ^ 2 + 2 * e i * coord x i * coord x (i + 1))

theorem chainValue_cons {r : ℕ} (a e : ℕ → ℝ) (t : ℝ) (y : Fin r → ℝ) :
    chainValue (r + 1) a e (Fin.cons t y) = a 0 * t ^ 2 + 2 * e 0 * t * coord y 0 +
      chainValue r (fun i => a (i + 1)) (fun i => e (i + 1)) y := by
  rw [chainValue, sum_range_succ', chainValue]
  simp only [coord_cons_zero, coord_cons_succ]
  ring

theorem chainValue_empty (a e : ℕ → ℝ) (x : Fin 0 → ℝ) : chainValue 0 a e x = 0 := by
  simp [chainValue]

theorem chainValue_shift_first {r : ℕ} (a e : ℕ → ℝ) (δ : ℝ) (y : Fin r → ℝ) :
    chainValue r (fun i => if i = 0 then a 0 + δ else a i) e y =
      chainValue r a e y + δ * coord y 0 ^ 2 := by
  rcases r with _ | r
  · simp [chainValue, coord_empty]
  · rw [chainValue, chainValue, sum_range_succ', sum_range_succ']
    simp only [if_true, Nat.succ_ne_zero, if_false]
    ring

/-- `cont a e (r-1) / cont a e r` for `r ≥ 1`, and `0` for `r = 0`. -/
def rootRatio {K : Type*} [Field K] (a e : ℕ → K) (r : ℕ) : K :=
  if r = 0 then 0 else cont a e (r - 1) / cont a e r

/-- The continuants `cont a e 0, ..., cont a e r`. -/
def contList {K : Type*} [CommRing K] (a e : ℕ → K) (r : ℕ) : List K :=
  (List.range (r + 1)).map (cont a e)

omit [FiniteDimensional ℝ W] in
/-- Continuants, their list and the root ratio commute with the cast `ℚ → ℝ`. -/
theorem cont_ratCast (a e : ℕ → ℚ) (r : ℕ) :
    cont (fun i => (a i : ℝ)) (fun i => (e i : ℝ)) r = ((cont a e r : ℚ) : ℝ) ∧
      variations (contList (fun i => (a i : ℝ)) (fun i => (e i : ℝ)) r) =
        variations (contList a e r) ∧
      rootRatio (fun i => (a i : ℝ)) (fun i => (e i : ℝ)) r = ((rootRatio a e r : ℚ) : ℝ) := by
  have hc : ∀ k, cont (fun i => (a i : ℝ)) (fun i => (e i : ℝ)) k = ((cont a e k : ℚ) : ℝ) :=
    fun k => by simpa using cont_map a e (Rat.castHom ℝ) k
  refine ⟨hc r, ?_, ?_⟩
  · have hl : contList (fun i => (a i : ℝ)) (fun i => (e i : ℝ)) r =
        (contList a e r).map (fun q : ℚ => (q : ℝ)) := by
      simp [contList, List.map_map, Function.comp_def, hc]
    rw [hl, variations_map _ (fun x => by simp) (fun x => by simp)]
  · unfold rootRatio
    split_ifs
    · simp
    · rw [hc, hc, Rat.cast_div]

omit [FiniteDimensional ℝ W] in
/-- `(t, (y, w)) ↦ (Fin.cons t y, w)`. -/
def consEquiv (m : ℕ) : (ℝ × ((Fin m → ℝ) × W)) ≃ₗ[ℝ] ((Fin (m + 1) → ℝ) × W) :=
  (LinearEquiv.prodAssoc ℝ ℝ (Fin m → ℝ) W).symm.trans
    ((Fin.consLinearEquiv ℝ (fun _ : Fin (m + 1) => ℝ)).prodCongr (LinearEquiv.refl ℝ W))

omit [FiniteDimensional ℝ W] in
theorem consEquiv_apply (m : ℕ) (t : ℝ) (y : Fin m → ℝ) (w : W) :
    consEquiv m (t, (y, w)) = (Fin.cons t y, w) := rfl

omit [FiniteDimensional ℝ W] in
private theorem sig_cons {m : ℕ} (Q : QuadraticForm ℝ ((Fin (m + 1) → ℝ) × W)) :
    sigPos Q = sigPos (Q.comp (consEquiv m).toLinearMap) ∧
      sigNeg Q = sigNeg (Q.comp (consEquiv m).toLinearMap) ∧
      finrank ℝ Q.radical = finrank ℝ (Q.comp (consEquiv m).toLinearMap).radical :=
  sig_equivalent (QuadraticMap.Equivalent.symm ⟨⟨consEquiv m, fun _ => rfl⟩⟩)

private theorem cont_pivot {a e : ℕ → ℝ} (ha : a 0 ≠ 0) (k : ℕ) :
    a 0 * cont (fun i => if i = 0 then a 1 - e 0 ^ 2 / a 0 else a (i + 1))
      (fun i => e (i + 1)) k = cont a e (k + 1) := by
  have h : ∀ k, a 0 * cont (fun i => if i = 0 then a 1 - e 0 ^ 2 / a 0 else a (i + 1))
      (fun i => e (i + 1)) k = cont a e (k + 1) ∧
      a 0 * cont (fun i => if i = 0 then a 1 - e 0 ^ 2 / a 0 else a (i + 1))
        (fun i => e (i + 1)) (k + 1) = cont a e (k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [cont_zero, cont_one], ?_⟩
      rw [cont_one, cont_succ_succ, cont_one, cont_zero]
      simp only [if_true]
      field_simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [cont_succ_succ, cont_succ_succ (a := a), ← ih.1, ← ih.2]
      simp only [Nat.succ_ne_zero, if_false]
      ring
  exact (h k).1

private theorem cont_pair {a e : ℕ → ℝ} (ha : a 0 = 0) (k : ℕ) :
    cont a e (k + 2) = -(e 0 ^ 2) * cont (fun i => a (i + 2)) (fun i => e (i + 2)) k := by
  have h : ∀ k, cont a e (k + 2) =
      -(e 0 ^ 2) * cont (fun i => a (i + 2)) (fun i => e (i + 2)) k ∧
      cont a e (k + 3) = -(e 0 ^ 2) * cont (fun i => a (i + 2)) (fun i => e (i + 2)) (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [cont_succ_succ, cont_one, cont_zero, ha, cont_zero]; ring, ?_⟩
      rw [cont_succ_succ, cont_succ_succ, cont_one, cont_zero, ha, cont_one]
      ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [cont_succ_succ (a := a), ih.1, ih.2, cont_succ_succ (k := k)]
      ring
  exact (h k).1

private theorem contList_pivot {a e : ℕ → ℝ} (ha : a 0 ≠ 0) (m : ℕ) :
    variations (contList a e (m + 1)) = (if a 0 < 0 then 1 else 0) +
      variations (contList (fun i => if i = 0 then a 1 - e 0 ^ 2 / a 0 else a (i + 1))
        (fun i => e (i + 1)) m) := by
  set a' := fun i => if i = 0 then a 1 - e 0 ^ 2 / a 0 else a (i + 1)
  have hl : contList a e (m + 1) = 1 :: (contList a' (fun i => e (i + 1)) m).map (a 0 * ·) := by
    rw [contList, range_succ_map, contList, List.map_map, cont_zero]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    exact (cont_pivot ha k).symm
  rw [hl]
  have hl' : contList a' (fun i => e (i + 1)) m =
      1 :: (List.range m).map (fun k => cont a' (fun i => e (i + 1)) (k + 1)) := by
    rw [contList, range_succ_map, cont_zero]
  rw [hl', variations, variations, List.map_cons]
  simp only [signFlips, one_ne_zero, if_false, mul_one, ha]
  have h01 : decide ((1 : ℝ) < 0) = false := by simp
  rw [h01, variations_scale ha]
  by_cases hneg : a 0 < 0 <;> simp [hneg]

private theorem contList_pair {a e : ℕ → ℝ} (ha : a 0 = 0) (he : e 0 ≠ 0) (m : ℕ) :
    variations (contList a e (m + 2)) =
      1 + variations (contList (fun i => a (i + 2)) (fun i => e (i + 2)) m) := by
  set c := -(e 0 ^ 2)
  have hc : c < 0 := by
    have := pow_pos (abs_pos.mpr he) 2
    rw [sq_abs] at this
    simp only [c]
    linarith
  have hl : contList a e (m + 2) = 1 :: 0 ::
      (contList (fun i => a (i + 2)) (fun i => e (i + 2)) m).map (c * ·) := by
    rw [contList, range_succ_map, range_succ_map, contList, List.map_map, cont_zero, cont_one, ha]
    congr 2
    refine List.map_congr_left fun k _ => ?_
    exact cont_pair ha k
  rw [hl]
  have hl' : contList (fun i => a (i + 2)) (fun i => e (i + 2)) m =
      1 :: (List.range m).map
        (fun k => cont (fun i => a (i + 2)) (fun i => e (i + 2)) (k + 1)) := by
    rw [contList, range_succ_map, cont_zero]
  rw [hl', variations, variations, List.map_cons]
  simp only [signFlips, one_ne_zero, if_false, if_true, mul_one, hc.ne]
  have h01 : decide ((1 : ℝ) < 0) = false := by simp
  have hcd : decide (c < 0) = true := by simp [hc]
  rw [h01, hcd, ← hcd, variations_scale hc.ne]
  simp [hc]

/-- Signature of an attached chain. Let `Q` on `(Fin r → ℝ) × W` have the value
`chainValue r a e x + 2 x_(r-1) β w + R w`, every `e i` with `i + 1 < r` be nonzero, and
`cont a e r ≠ 0` or `β = 0`. With `R' = R - rootRatio a e r • β²` and `V` the number of sign
changes of `cont a e 0, ..., cont a e r` after deleting zeros: `sigNeg Q = V + sigNeg R'`,
`sigPos Q + V + [cont a e r = 0] = r + sigPos R'`, and the radical of `Q` has dimension
`[cont a e r = 0]` plus that of `R'`. -/
theorem chain_signature : ∀ (r : ℕ) (a e : ℕ → ℝ) (β : W →ₗ[ℝ] ℝ) (R : QuadraticForm ℝ W)
    (Q : QuadraticForm ℝ ((Fin r → ℝ) × W)), (∀ i, i + 1 < r → e i ≠ 0) →
    (cont a e r ≠ 0 ∨ β = 0) →
    (∀ x w, Q (x, w) = chainValue r a e x + 2 * coord x (r - 1) * β w + R w) →
    sigNeg Q = variations (contList a e r) + sigNeg (R - rootRatio a e r • linMulLin β β) ∧
      sigPos Q + variations (contList a e r) + (if cont a e r = 0 then 1 else 0) =
        r + sigPos (R - rootRatio a e r • linMulLin β β) ∧
      finrank ℝ Q.radical = (if cont a e r = 0 then 1 else 0) +
        finrank ℝ (R - rootRatio a e r • linMulLin β β).radical := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a e β R Q he hD hQ
  rcases r with _ | m
  · -- empty chain
    have hR : R - rootRatio a e 0 • linMulLin β β = R := by simp [rootRatio]
    obtain ⟨p, n, z⟩ := sig_emptyFactor R (Q := Q) fun x w => by
      rw [hQ, chainValue_empty, coord_empty]
      ring
    rw [hR, p, n, z]
    have hl : contList a e 0 = [1] := rfl
    simp [hl, variations, signFlips, cont_zero]
  obtain ⟨cp, cn, cz⟩ := sig_cons Q
  by_cases ha : a 0 = 0
  · rcases m with _ | m
    · -- single coordinate with zero diagonal: a free coordinate, `β = 0`
      have hβ : β = 0 := hD.resolve_left (by rw [cont_one, ha]; simp)
      subst hβ
      have hR : R - rootRatio a e 1 • linMulLin (0 : W →ₗ[ℝ] ℝ) 0 = R := by
        ext w
        simp
      obtain ⟨p, n, z⟩ := sig_freeCoordinate (R.comp (LinearMap.snd ℝ (Fin 0 → ℝ) W))
        (Q := Q.comp (consEquiv 0).toLinearMap) fun t y => by
          obtain ⟨y, w⟩ := y
          change Q (Fin.cons t y, w) = R w
          rw [hQ, chainValue_cons, chainValue_empty, coord_empty, ha]
          simp
      obtain ⟨p', n', z'⟩ := sig_emptyFactor R (Q := R.comp (LinearMap.snd ℝ (Fin 0 → ℝ) W))
        fun _ _ => rfl
      rw [hR, cp, cn, cz, p, n, z, p', n', z']
      have hl : contList a e 1 = [1, a 0] := rfl
      simp [hl, variations, signFlips, ha, cont_one]
      omega
    · -- pair pivot on the first two coordinates
      have he0 : e 0 ≠ 0 := he 0 (by omega)
      set Qc := Q.comp (consEquiv (m + 1)).toLinearMap
      let Qcc : QuadraticForm ℝ (ℝ × (ℝ × ((Fin m → ℝ) × W))) :=
        Qc.comp ((LinearEquiv.refl ℝ ℝ).prodCongr (consEquiv m)).toLinearMap
      have hcc : Qcc = Qc.comp ((LinearEquiv.refl ℝ ℝ).prodCongr (consEquiv m)).toLinearMap := rfl
      obtain ⟨ccp, ccn, ccz⟩ := sig_equivalent (QuadraticMap.Equivalent.symm
        ⟨⟨(LinearEquiv.refl ℝ ℝ).prodCongr (consEquiv m), fun _ => rfl⟩⟩ :
          QuadraticMap.Equivalent Qc Qcc)
      have hval : ∀ t s y w, Qcc (t, (s, (y, w))) = Q (Fin.cons t (Fin.cons s y), w) :=
        fun _ _ _ _ => rfl
      rcases m with _ | m
      · -- chain of length two
        obtain ⟨p, n, z⟩ := sig_pairPivot he0 (a 1) (β ∘ₗ LinearMap.snd ℝ (Fin 0 → ℝ) W)
          (R.comp (LinearMap.snd ℝ (Fin 0 → ℝ) W)) (Q := Qcc) fun t s y => by
            obtain ⟨y, w⟩ := y
            rw [hval, hQ, chainValue_cons, chainValue_cons, chainValue_empty, coord_empty,
              coord_cons_succ, coord_cons_zero, ha]
            simp only [LinearMap.comp_apply, LinearMap.snd_apply, QuadraticMap.comp_apply]
            ring
        obtain ⟨p', n', z'⟩ := sig_emptyFactor R (Q := R.comp (LinearMap.snd ℝ (Fin 0 → ℝ) W))
          fun _ _ => rfl
        have h2 : cont a e 2 = -(e 0 ^ 2) := by
          rw [cont_succ_succ, cont_one, cont_zero, ha]
          ring
        have hne : cont a e 2 ≠ 0 := by
          rw [h2]
          exact neg_ne_zero.mpr (pow_ne_zero 2 he0)
        have hR : R - rootRatio a e 2 • linMulLin β β = R := by
          simp [rootRatio, cont_one, ha]
        have hv : variations (contList a e 2) = 1 := by
          have := contList_pair (a := a) ha he0 0
          have hl : contList (fun i => a (i + 2)) (fun i => e (i + 2)) 0 = [1] := rfl
          rw [this, hl]
          simp [variations, signFlips]
        rw [hR, hv, if_neg hne, cp, cn, cz, ccp, ccn, ccz, p, n, z, p', n', z']
        omega
      · -- chain of length at least three
        set a'' := fun i => a (i + 2)
        set e'' := fun i => e (i + 2)
        let Q2 : QuadraticForm ℝ ((Fin (m + 1) → ℝ) × W) :=
          Qcc.comp ((LinearMap.inr ℝ ℝ _).comp (LinearMap.inr ℝ ℝ _))
        have hQ2 : ∀ x w, Q2 (x, w) = chainValue (m + 1) a'' e'' x +
            2 * coord x (m + 1 - 1) * β w + R w := fun x w => by
          change Q (Fin.cons 0 (Fin.cons 0 x), w) = _
          rw [hQ, chainValue_cons, chainValue_cons, coord_cons_zero, Nat.add_sub_cancel,
            Nat.add_sub_cancel, coord_cons_succ, coord_cons_succ]
          simp only [a'', e'']
          ring
        obtain ⟨p, n, z⟩ := sig_pairPivot he0 (a 1)
          ((e 1) • (coordL (m + 1) 0 ∘ₗ LinearMap.fst ℝ (Fin (m + 1) → ℝ) W)) Q2
          (Q := Qcc) fun t s y => by
            obtain ⟨y, w⟩ := y
            rw [hval, hQ, chainValue_cons, chainValue_cons, coord_cons_zero, Nat.add_sub_cancel,
              coord_cons_succ, coord_cons_succ, ha]
            change _ = _ + _ + _ + Q (Fin.cons 0 (Fin.cons 0 y), w)
            rw [hQ, chainValue_cons, chainValue_cons, coord_cons_zero, Nat.add_sub_cancel,
              coord_cons_succ, coord_cons_succ]
            simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply,
              coordL_apply, smul_eq_mul, zero_add]
            ring
        have he'' : ∀ i, i + 1 < m + 1 → e'' i ≠ 0 := fun i hi => he (i + 2) (by omega)
        have hc := cont_pair (e := e) ha (m + 1)
        have hD'' : cont a'' e'' (m + 1) ≠ 0 ∨ β = 0 := by
          rcases hD with h | h
          · left
            intro h0
            apply h
            rw [show m + 1 + 1 + 1 = m + 1 + 2 by ring, hc, h0, mul_zero]
          · exact Or.inr h
        obtain ⟨ip, in', iz⟩ := ih (m + 1) (by omega) a'' e'' β R Q2 he'' hD'' hQ2
        have hratio : rootRatio a'' e'' (m + 1) = rootRatio a e (m + 1 + 1 + 1) := by
          have hc' := cont_pair (e := e) ha m
          have hc2 : cont a e (m + 1 + 1 + 1) = -(e 0 ^ 2) * cont a'' e'' (m + 1) := hc
          have hc3 : cont a e (m + 1 + 1) = -(e 0 ^ 2) * cont a'' e'' m := hc'
          simp only [rootRatio, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          rw [hc2, hc3, mul_div_mul_left _ _ (neg_ne_zero.mpr (pow_ne_zero 2 he0))]
        have hzero : (cont a e (m + 1 + 1 + 1) = 0) ↔ (cont a'' e'' (m + 1) = 0) := by
          have hc2 : cont a e (m + 1 + 1 + 1) = -(e 0 ^ 2) * cont a'' e'' (m + 1) := hc
          rw [hc2, mul_eq_zero]
          simp [he0]
        have hv : variations (contList a e (m + 1 + 1 + 1)) =
            1 + variations (contList a'' e'' (m + 1)) := contList_pair (a := a) ha he0 (m + 1)
        rw [← hratio]
        by_cases h0 : cont a e (m + 1 + 1 + 1) = 0
        · rw [if_pos h0]
          rw [if_pos (hzero.mp h0)] at in' iz
          refine ⟨?_, ?_, ?_⟩ <;> omega
        · rw [if_neg h0]
          rw [if_neg (fun h => h0 (hzero.mpr h))] at in' iz
          refine ⟨?_, ?_, ?_⟩ <;> omega
  · -- nonzero pivot on the first coordinate
    set Qc := Q.comp (consEquiv m).toLinearMap
    rcases m with _ | m
    · -- chain of length one
      have hR : R.comp (LinearMap.snd ℝ (Fin 0 → ℝ) W) - (a 0)⁻¹ •
          linMulLin (β ∘ₗ LinearMap.snd ℝ (Fin 0 → ℝ) W) (β ∘ₗ LinearMap.snd ℝ (Fin 0 → ℝ) W) =
          (R - rootRatio a e (0 + 1) • linMulLin β β).comp (LinearMap.snd ℝ (Fin 0 → ℝ) W) := by
        ext ⟨x, w⟩
        simp [rootRatio, cont_one, cont_zero, linMulLin_apply]
      obtain ⟨p, n, z⟩ := sig_pivot ha (β ∘ₗ LinearMap.snd ℝ (Fin 0 → ℝ) W)
        (R.comp (LinearMap.snd ℝ (Fin 0 → ℝ) W)) (Q := Qc) fun t y => by
          obtain ⟨y, w⟩ := y
          change Q (Fin.cons t y, w) = _
          rw [hQ, chainValue_cons, chainValue_empty, coord_empty, coord_cons_zero]
          simp only [LinearMap.comp_apply, LinearMap.snd_apply, QuadraticMap.comp_apply]
          ring
      rw [hR] at p n z
      obtain ⟨p', n', z'⟩ := sig_emptyFactor (R - rootRatio a e (0 + 1) • linMulLin β β)
        (Q := (R - rootRatio a e (0 + 1) • linMulLin β β).comp (LinearMap.snd ℝ (Fin 0 → ℝ) W))
        fun _ _ => rfl
      have hv : variations (contList a e (0 + 1)) = if a 0 < 0 then 1 else 0 := by
        have hl : contList (fun i => if i = 0 then a 1 - e 0 ^ 2 / a 0 else a (i + 1))
            (fun i => e (i + 1)) 0 = [1] := rfl
        rw [contList_pivot ha 0, hl]
        simp [variations, signFlips]
      have hc1 : cont a e (0 + 1) = a 0 := rfl
      rw [hc1, if_neg ha]
      by_cases hneg : a 0 < 0
      · rw [if_pos hneg] at hv n
        rw [if_neg (not_lt.mpr hneg.le)] at p
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · have hpos : 0 < a 0 := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm ha)
        rw [if_neg hneg] at hv n
        rw [if_pos hpos] at p
        refine ⟨?_, ?_, ?_⟩ <;> omega
    · -- chain of length at least two
      set a' := fun i => if i = 0 then a 1 - e 0 ^ 2 / a 0 else a (i + 1)
      set e' := fun i => e (i + 1)
      let Q1 : QuadraticForm ℝ ((Fin (m + 1) → ℝ) × W) := Qc.comp (LinearMap.inr ℝ ℝ _)
      let ℓ : ((Fin (m + 1) → ℝ) × W) →ₗ[ℝ] ℝ :=
        (e 0) • (coordL (m + 1) 0 ∘ₗ LinearMap.fst ℝ (Fin (m + 1) → ℝ) W)
      have hval1 : ∀ x w, Q1 (x, w) = chainValue (m + 1) (fun i => a (i + 1)) e' x +
          2 * coord x m * β w + R w := fun x w => by
        change Q (Fin.cons 0 x, w) = _
        rw [hQ, chainValue_cons, Nat.add_sub_cancel, coord_cons_succ]
        simp only [e']
        ring
      obtain ⟨p, n, z⟩ := sig_pivot ha ℓ Q1 (Q := Qc) fun t y => by
        obtain ⟨y, w⟩ := y
        change Q (Fin.cons t y, w) = _
        rw [hQ, chainValue_cons, Nat.add_sub_cancel, coord_cons_succ, hval1]
        simp only [ℓ, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          coordL_apply, smul_eq_mul]
        ring
      have hQ2 : ∀ x w, (Q1 - (a 0)⁻¹ • linMulLin ℓ ℓ) (x, w) =
          chainValue (m + 1) a' e' x + 2 * coord x (m + 1 - 1) * β w + R w := fun x w => by
        have hshift := chainValue_shift_first (r := m + 1) (fun i => a (i + 1)) e'
          (-(e 0 ^ 2 / a 0)) x
        have ha' : a' = fun i => if i = 0 then a (0 + 1) + -(e 0 ^ 2 / a 0) else a (i + 1) := by
          funext i
          by_cases hi : i = 0 <;> simp [a', hi, sub_eq_add_neg]
        rw [QuadraticMap.sub_apply, QuadraticMap.smul_apply, hval1, ha', hshift]
        simp only [ℓ, linMulLin_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.fst_apply, coordL_apply, smul_eq_mul, Nat.add_sub_cancel]
        field_simp
        ring
      have he' : ∀ i, i + 1 < m + 1 → e' i ≠ 0 := fun i hi => he (i + 1) (by omega)
      have hc : a 0 * cont a' e' (m + 1) = cont a e (m + 1 + 1) := cont_pivot ha (m + 1)
      have hD' : cont a' e' (m + 1) ≠ 0 ∨ β = 0 := by
        rcases hD with h | h
        · left
          intro h0
          apply h
          rw [← hc, h0, mul_zero]
        · exact Or.inr h
      obtain ⟨ip, in', iz⟩ := ih (m + 1) (by omega) a' e' β R _ he' hD' hQ2
      have hratio : rootRatio a' e' (m + 1) = rootRatio a e (m + 1 + 1) := by
        have hc' : a 0 * cont a' e' m = cont a e (m + 1) := cont_pivot ha m
        simp only [rootRatio, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [← hc, ← hc', mul_div_mul_left _ _ ha]
      have hzero : (cont a e (m + 1 + 1) = 0) ↔ (cont a' e' (m + 1) = 0) := by
        rw [← hc, mul_eq_zero]
        simp [ha]
      have hv : variations (contList a e (m + 1 + 1)) =
          (if a 0 < 0 then 1 else 0) + variations (contList a' e' (m + 1)) :=
        contList_pivot ha (m + 1)
      rw [← hratio]
      by_cases h0 : cont a e (m + 1 + 1) = 0
      · rw [if_pos h0]
        rw [if_pos (hzero.mp h0)] at in' iz
        by_cases hneg : a 0 < 0
        · rw [if_pos hneg] at hv n
          rw [if_neg (not_lt.mpr hneg.le)] at p
          refine ⟨?_, ?_, ?_⟩ <;> omega
        · have hpos : 0 < a 0 := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm ha)
          rw [if_neg hneg] at hv n
          rw [if_pos hpos] at p
          refine ⟨?_, ?_, ?_⟩ <;> omega
      · rw [if_neg h0]
        rw [if_neg (fun h => h0 (hzero.mpr h))] at in' iz
        by_cases hneg : a 0 < 0
        · rw [if_pos hneg] at hv n
          rw [if_neg (not_lt.mpr hneg.le)] at p
          refine ⟨?_, ?_, ?_⟩ <;> omega
        · have hpos : 0 < a 0 := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm ha)
          rw [if_neg hneg] at hv n
          rw [if_pos hpos] at p
          refine ⟨?_, ?_, ?_⟩ <;> omega

end Chains

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
