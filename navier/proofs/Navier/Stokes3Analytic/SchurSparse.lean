import Navier.Stokes3Analytic.SchurReplay
import Navier.Stokes3Analytic.SchurSparseDef

/-! Sparse kernel replay of a signed Schur witness: the replacement of the dense recomputation of
`SchurReplay.lean` by incidences derived in the kernel.

The checker and the record type are defined without Mathlib in `SchurSparseDef.lean`; this file
proves them sound, and proves the native checker `sectorOkFast`, `gatesOkFast` equal to them
(`sectorOk_eq_fast`, `gatesOk_eq_fast`, `verifySparse_eq_fast`): the native definitions only
bind the shared values once, so the proofs are unfolding and `List.map_map`.

`SparseData` is the record of `src/cartesian/stokes3/certificate/energy/lean.rs`: the scalars and
thresholds of `SchurData`, the translated sine rows `(l, v)` sorted by `l`, their upper roots, the
low representatives and the witness rows of both sectors; no column, incidence or matrix.
`verifySparse` decides every hypothesis of `coercive_of_sineRows_leray`, the gates through those
of `SchurReplay` (`toSchur`), and `verifySparse_sound` holds for every record.

Incidences. For a low pair `r` the candidates are the four translates `r + l`, `r - l`, `-r + l`,
`-r - l` of the rows (`streams`); with the rows sorted they are four monotone lists, merged
without sorting (`merged`, a permutation by `mergeF_perm`). Every entry of `strainQ` and
`projCrossQ` is a sum over these candidates filtered by integer equality of frequencies
(`strainT_streams`, `crossT_streams`, `part_colT`): the omitted rows contribute zero because the
phase of a pair vanishes off `± r`. The candidates are classified low or high once
(`gapOk`), the high columns are their high frequencies (`Tz`, `columns_eq` through
`crossColumns_eq_filter`), and joins of sorted lists (`joinF`, `joinF_sum`) replace every search.

Strain. The low candidates of `r` meet the sorted signed representatives (`sreps`) in one join
(`lowHits`); the hits of a pair `r'` (`srow`) are at most four, and each contributes
`gam (n . b') (b . w) / (4 D δ)`, floored and ceiled at scale `2^e` (`strain_encl`).

Cross. By reality (`gT_neg`) the projected Gram is twice its sum over the positive high columns
(`proj_split`). There the projected cross factor of a candidate,
`sc0 (N U - n (n . U)) / (4 D δ N)` with `sc0 = 2^64 + qmix`, is floored (`cvalA`) and grouped by column
(`groups`, at most two candidates each); the floored factor `Gt` is within `cnt ≤ 2` of the exact
one (`cross_err`). `G Gᵀ` is exact by packing the columns of all pairs (`global`, `cols`,
`pack`) as numbers in base `X = 2^B + qmix`, `2^B > 2 ρ o`, and reading the digits of `sum_k G_sk pack_k`
(`gram_eq`); the error `2 (2 ρ_i + 2 ρ_j + 6 H)` bounds `|sc0^2 P - 2 G Gᵀ|` (`cross_encl`).

Residual. Each entry of the Schur matrix is enclosed at scale `R = sc0^2` by integers (`mLo`,
`mHi`, `entry_encl`) through the pinned `pi`, `R (2 C Cᵀ)` is enclosed from the exact packed product
of `SchurReplay` (`kq_eq`, `k_encl`), and each row of the residual is Gershgorin dominated
(`rowOk`). The work per row is shared through the pair records `PInfo`.

Kernel cost. The odd `qmix` keeps the scales and bases off multiples of `2^64`, which the kernel
hashes alike. Integer operations go through constructor matches (`zadd`, `zmul`, `ltZ`) and the
maxima through natural subtraction (`nmax`), so that no `ite` returns an unevaluated argument. -/

namespace Navier.Stokes3Analytic.SchurSparse

open Bilinear Lattice Energy EnergyBasis SchurReplay SchurReplay.SchurData Matrix

namespace SparseData

variable (S : SparseData)

/-- The gates of `SchurReplay` without the columns, low representatives, every candidate
classified. -/
def gatesOk : Bool :=
  scalarsOk S.toSchur && repsOk S.toSchur && rowsOk S.toSchur && rootsOk S.toSchur &&
    completeOk S.toSchur && S.reps.all (fun r => decide (S.toSchur.nsq r ≤ S.Flo)) &&
    (List.finRange S.k).all S.gapOk

end SparseData

/-- The sparse replay: the gates and both sectors. -/
def verifySparse (S : SparseData) : Bool := S.gatesOk && S.sectorOk .cosine && S.sectorOk .sine

/-! ## Soundness -/

/-! ### The named triple operations -/

theorem mulT_eq (a b : Z3) : mulT a b = a * b := rfl

theorem negT_eq (a : Z3) : negT a = -a := rfl

theorem addP_eq (a b : Z3 × Z3) : addP a b = a + b := rfl

theorem nsqT_eq (S : SchurData) (t : Z3) : nsqT S.c t = S.nsq t := rfl

/-- The triple of a function on `Fin 3`. -/
def tri (n : Fin 3 → ℤ) : Z3 := (n 0, n 1, n 2)

theorem firstT_tri (n : Fin 3 → ℤ) : firstT (tri n) = tri (first (pivot n) n) := by
  unfold firstT pivot tri
  split_ifs <;> simp [first]

theorem cross3_tri (a b : Fin 3 → ℤ) : cross3 (tri a) (tri b) = tri (cross a b) := rfl

theorem bTz_eq (S : SchurData) (i : S.Ix) : bTz S.c (S.reps.get i.2.1) i.2.2 = S.bT i := by
  obtain ⟨σ, p, a⟩ := i
  have hn : mulT S.c (S.reps.get p) = tri (wave S.cv (S.rp p)) := rfl
  have hb : S.bT (σ, p, a) = tri (transverse (wave S.cv (S.rp p)) a) := rfl
  rw [hb]
  fin_cases a
  · simp only [bTz, hn, firstT_tri]; rfl
  · simp only [bTz, hn, firstT_tri, cross3_tri]; rfl

theorem SparseData.nsqT_toSchur (S : SparseData) (t : Z3) : nsqT S.c t = S.toSchur.nsq t := rfl

theorem SparseData.ax_eq (S : SparseData) (σ : Sector) (p : Fin S.k) (a : Fin 2) :
    S.ax p a = S.toSchur.bT (σ, p, a) :=
  bTz_eq S.toSchur (σ, p, a)


theorem zadd_eq (a b : ℤ) : zadd a b = a + b := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [zadd, Nat.blt_eq] <;>
    (try split_ifs) <;> simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.add_eq, Nat.sub_eq,
      Nat.succ_eq_add_one] <;> omega

theorem zneg_eq (a : ℤ) : zneg a = -a := by
  rcases a with (_ | a) | a <;> simp [zneg, Int.negSucc_eq]

theorem zsub_eq (a b : ℤ) : zsub a b = a - b := by
  rw [zsub, zadd_eq, zneg_eq, sub_eq_add_neg]

theorem zmul_eq (a b : ℤ) : zmul a b = a * b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [zmul, zneg_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.mul_eq,
      Nat.succ_eq_add_one] <;> push_cast <;> ring

theorem zdiv_eq (a b : ℤ) : zdiv a b = a / b := by
  rcases a with a | a <;> rcases b with (_ | b) | b <;> rfl

theorem add3z_eq (a b : Z3) : add3z a b = a + b := by simp only [add3z, zadd_eq]; rfl

theorem sub3z_eq (a b : Z3) : sub3z a b = a - b := by simp only [sub3z, zsub_eq]; rfl

theorem neg3z_eq (a : Z3) : neg3z a = -a := by simp only [neg3z, zneg_eq]; rfl

theorem mul3z_eq (c a : Z3) : mul3z c a = c * a := by simp only [mul3z, zmul_eq]; rfl

theorem dot3z_eq (a b : Z3) : dot3z a b = dot3 a b := by simp [dot3z, dot3, zadd_eq, zmul_eq]

/-! ### Comparisons -/

theorem ltZ_iff (a b : ℤ) : ltZ a b = true ↔ a < b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [ltZ, Nat.blt_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, Bool.false_eq_true, false_iff,
      true_iff, not_lt] <;> omega

theorem eqZ_iff (a b : ℤ) : eqZ a b = true ↔ a = b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [eqZ, Nat.beq_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, Bool.false_eq_true,
      false_iff] <;> omega

theorem lt3_iff (a b : Z3) : lt3 a b = true ↔
    a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2))) := by
  simp [lt3, ltZ_iff, eqZ_iff]

theorem eq3_iff (a b : Z3) : eq3 a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp [eq3, eqZ_iff]

theorem pos3_iff (q : Z3) : pos3 q = true ↔ Positive q.mode := by
  simp [pos3, ltZ_iff, eqZ_iff, Positive, Z3.mode]

theorem lt3_trans {a b c : Z3} (h1 : lt3 a b = true) (h2 : lt3 b c = true) : lt3 a c = true := by
  rw [lt3_iff] at *
  omega

theorem lt3_of_lt_of_not {a b c : Z3} (h1 : lt3 a b = true) (h2 : ¬lt3 c b = true) :
    lt3 a c = true := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  rw [lt3_iff] at *
  simp only at *
  omega

theorem lt3_ne {a b : Z3} (h : lt3 a b = true) : a ≠ b := by
  rintro rfl
  rw [lt3_iff] at h
  omega

theorem eq_of_not_lt3 {a b : Z3} (h1 : ¬lt3 a b = true) (h2 : ¬lt3 b a = true) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  rw [lt3_iff] at h1 h2
  simp only [Prod.mk.injEq] at *
  omega

theorem not_lt3_trans {a b c : Z3} (h1 : ¬lt3 b a = true) (h2 : ¬lt3 c b = true) :
    ¬lt3 c a = true := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  rw [lt3_iff] at *
  simp only at *
  omega

/-! ### Merges -/

theorem mergeF_perm {α : Type} (lt : α → α → Bool) :
    ∀ (n : ℕ) (xs ys : List α), (mergeF lt n xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp [mergeF]
  | _ + 1, [], ys => by simp [mergeF]
  | _ + 1, x :: xs, [] => by simp [mergeF]
  | n + 1, x :: xs, y :: ys => by
    unfold mergeF
    split_ifs
    · refine ((mergeF_perm lt n (x :: xs) ys).cons y).trans ?_
      simpa using (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm
    · exact (mergeF_perm lt n xs (y :: ys)).cons x

theorem mergePairs_perm {α : Type} (lt : α → α → Bool) :
    ∀ ls : List (List α), (mergePairs lt ls).flatten.Perm ls.flatten
  | a :: b :: rest => by
    simp only [mergePairs, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeF_perm lt _ a b).append (mergePairs_perm lt rest)
  | [] => by simp [mergePairs]
  | [a] => by simp [mergePairs]

theorem mergeAll_perm {α : Type} (lt : α → α → Bool) :
    ∀ (n : ℕ) (ls : List (List α)), (mergeAll lt n ls).Perm ls.flatten
  | 0, ls => by simp [mergeAll]
  | _ + 1, [] => by simp [mergeAll]
  | _ + 1, [l] => by simp [mergeAll]
  | n + 1, a :: b :: rest => (mergeAll_perm lt n _).trans (mergePairs_perm lt _)

/-! ### Sorted lists -/

theorem strict_pairwise {α : Type} (key : α → Z3) :
    ∀ l : List α, strict key l = true → l.Pairwise fun a b => lt3 (key a) (key b) = true
  | [] , _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: rest, h => by
    simp only [strict, Bool.and_eq_true] at h
    have ih := strict_pairwise key (b :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt3_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem nondec_pairwise {α : Type} (key : α → Z3) :
    ∀ l : List α, nondec key l = true → l.Pairwise fun a b => ¬lt3 (key b) (key a) = true
  | [] , _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: rest, h => by
    simp only [nondec, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ih := nondec_pairwise key (b :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    have h1 : ¬lt3 (key b) (key a) = true := by simp [h.1]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · exact not_lt3_trans h1 (List.rel_of_pairwise_cons ih hc)

theorem pairwise_le_of_strict {α : Type} {key : α → Z3} {l : List α}
    (h : l.Pairwise fun a b => lt3 (key a) (key b) = true) :
    l.Pairwise fun a b => ¬lt3 (key b) (key a) = true :=
  h.imp fun {_ _} hab hba => lt3_ne (lt3_trans hab hba) rfl

/-! ### Joins -/

theorem sum_zero_of {α : Type} {M : Type*} [AddCommMonoid M] (l : List α) (f : α → M)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 :=
  List.sum_eq_zero fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h x hx

theorem joinF_sum {α β : Type} {M : Type*} [AddCommMonoid M] (kx : α → Z3) (ky : β → Z3)
    (F : α × β → M) : ∀ (n : ℕ) (xs : List α) (ys : List β), xs.length + ys.length ≤ n →
      (xs.Pairwise fun a b => ¬lt3 (kx b) (kx a) = true) →
      (ys.Pairwise fun a b => lt3 (ky a) (ky b) = true) →
      ((joinF kx ky n xs ys).map F).sum =
        (xs.map fun x => (ys.map fun y => if kx x = ky y then F (x, y) else 0).sum).sum
  | 0, xs, ys, hn, _, _ => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    simp [joinF]
  | _ + 1, [], ys, _, _, _ => by simp [joinF]
  | _ + 1, x :: xs, [], _, _, _ => by simp [joinF]
  | n + 1, x :: xs, y :: ys, hn, hxs, hys => by
    have hxs' := List.pairwise_cons.mp hxs
    have hys' := List.pairwise_cons.mp hys
    simp only [List.length_cons] at hn
    unfold joinF
    split_ifs with h1 h2
    · rw [joinF_sum kx ky F n xs (y :: ys) (by simp; omega) hxs'.2 hys]
      simp only [List.map_cons, List.sum_cons]
      rw [if_neg (lt3_ne h1), sum_zero_of _ _ fun y' hy' => if_neg (lt3_ne
        (lt3_trans h1 (hys'.1 y' hy'))), add_zero, zero_add]
    · rw [joinF_sum kx ky F n (x :: xs) ys (by simp; omega) hxs hys'.2]
      simp only [List.map_cons, List.sum_cons]
      rw [if_neg (Ne.symm (lt3_ne h2))]
      have : ∀ x' ∈ xs, (if kx x' = ky y then F (x', y) else 0) = 0 := fun x' hx' =>
        if_neg (Ne.symm (lt3_ne (lt3_of_lt_of_not h2 (hxs'.1 x' hx'))))
      rw [zero_add]
      congr 2
      refine List.map_congr_left fun x' hx' => ?_
      rw [this x' hx', zero_add]
    · have e := eq_of_not_lt3 h1 h2
      rw [List.map_cons, List.sum_cons, joinF_sum kx ky F n xs (y :: ys) (by simp; omega) hxs'.2
        hys]
      simp only [List.map_cons, List.sum_cons, if_pos e]
      rw [sum_zero_of ys _ fun y' hy' => if_neg (by
        rw [e]; exact lt3_ne (hys'.1 y' hy')), add_zero]

/-! ### Groups and runs -/

theorem groupsF_sum (σ : Sector) (sc : ℤ) (k : Z3) : ∀ (g : Grp) (xs : List Cand),
    ((groupsF σ sc g xs).map fun h => if h.1 = k then h.2 else 0).sum =
      (if g.1 = k then g.2 else 0) + (xs.map fun x => if x.q = k then (cval σ sc x, 1) else 0).sum
  | g, [] => by simp [groupsF]
  | g, x :: xs => by
    by_cases h : eq3 g.1 x.q = true
    · have e := (eq3_iff _ _).mp h
      unfold groupsF
      rw [if_pos h, groupsF_sum σ sc k _ xs]
      simp only [List.map_cons, List.sum_cons, ← add_assoc]
      congr 1
      by_cases hk : g.1 = k
      · simp [hk, ← e, addP_eq, Prod.ext_iff]
      · simp [hk, ← e]
    · unfold groupsF
      rw [if_neg h, List.map_cons, List.sum_cons, groupsF_sum σ sc k _ xs]
      simp only [List.map_cons, List.sum_cons]

theorem groupsF_key (σ : Sector) (sc : ℤ) : ∀ (g : Grp) (xs : List Cand), ∀ h ∈ groupsF σ sc g xs,
    h.1 = g.1 ∨ ∃ x ∈ xs, x.q = h.1
  | g, [], h, hh => by simp [groupsF] at hh; exact Or.inl (by rw [hh])
  | g, x :: xs, h, hh => by
    unfold groupsF at hh
    split_ifs at hh with e
    · rcases groupsF_key σ sc _ xs h hh with h1 | ⟨y, hy, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h2⟩
    · rcases List.mem_cons.mp hh with rfl | hh
      · exact Or.inl rfl
      · rcases groupsF_key σ sc _ xs h hh with h1 | ⟨y, hy, h2⟩
        · exact Or.inr ⟨x, List.mem_cons_self, h1.symm⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h2⟩

theorem runsF_sum {M : Type*} [AddCommMonoid M] (φ : ℕ × (Z3 × Z3) → M) (k : Z3) :
    ∀ (c : Col) (xs : List (ℕ × Grp)),
    ((runsF c xs).map fun d => if d.1 = k then (d.2.map φ).sum else 0).sum =
      (if c.1 = k then (c.2.map φ).sum else 0) +
        (xs.map fun x => if x.2.1 = k then φ (x.1, x.2.2.1) else 0).sum
  | c, [] => by simp [runsF]
  | c, x :: xs => by
    by_cases h : eq3 c.1 x.2.1 = true
    · have e := (eq3_iff _ _).mp h
      unfold runsF
      rw [if_pos h, runsF_sum φ k _ xs]
      simp only [List.map_cons, List.sum_cons, ← add_assoc]
      congr 1
      by_cases hk : c.1 = k
      · simp [hk, ← e, add_comm]
      · simp [hk, ← e]
    · unfold runsF
      rw [if_neg h, List.map_cons, List.sum_cons, runsF_sum φ k _ xs]
      simp

theorem runsF_entry : ∀ (c : Col) (xs : List (ℕ × Grp)), ∀ d ∈ runsF c xs, ∀ e ∈ d.2,
    e ∈ c.2 ∨ ∃ x ∈ xs, e = (x.1, x.2.2.1)
  | c, [], d, hd, e, he => by
    simp only [runsF, List.mem_singleton] at hd
    subst hd
    exact Or.inl he
  | c, x :: xs, d, hd, e, he => by
    unfold runsF at hd
    split_ifs at hd with h
    · rcases runsF_entry _ xs d hd e he with h1 | ⟨y, hy, h2⟩
      · rcases List.mem_cons.mp h1 with h1 | h1
        · exact Or.inr ⟨x, List.mem_cons_self, h1⟩
        · exact Or.inl h1
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h2⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inl he
      · rcases runsF_entry _ xs d hd e he with h1 | ⟨y, hy, h2⟩
        · simp only [List.mem_singleton] at h1
          exact Or.inr ⟨x, List.mem_cons_self, h1⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h2⟩


/-! ### Rows -/

theorem rat_scale (q : ℚ) {δ : ℕ} (h : q.den ∣ δ) (hδ : 0 < δ) :
    ((q.num * ((δ / q.den : ℕ) : ℤ) : ℤ) : ℚ) / δ = q := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_mul_pos_left hδ
  rw [Nat.mul_div_cancel_left _ q.den_pos]
  push_cast
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [mul_div_mul_right _ _ hk', Rat.num_div_den]

theorem toRowD_δ_pos (c : Z3) (D : ℕ) (r : Z3 × Q3) : 0 < (toRowD c D r).δ :=
  Nat.lcm_pos r.2.1.den_pos (Nat.lcm_pos r.2.2.1.den_pos r.2.2.2.den_pos)

theorem toRowD_v (c : Z3) (D : ℕ) (r : Z3 × Q3) :
    r.2.1 = ((toRowD c D r).w.1 : ℚ) / (toRowD c D r).δ ∧
      r.2.2.1 = ((toRowD c D r).w.2.1 : ℚ) / (toRowD c D r).δ ∧
      r.2.2.2 = ((toRowD c D r).w.2.2 : ℚ) / (toRowD c D r).δ := by
  have hδ := toRowD_δ_pos c D r
  refine ⟨(rat_scale _ ?_ hδ).symm, (rat_scale _ ?_ hδ).symm, (rat_scale _ ?_ hδ).symm⟩
  · exact Nat.dvd_lcm_left _ _
  · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
  · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)

theorem qdot_row (c b : Z3) (D : ℕ) (r : Z3 × Q3) :
    qdot b r.2 = (dot3 b (toRowD c D r).w : ℚ) / (toRowD c D r).δ := by
  obtain ⟨h1, h2, h3⟩ := toRowD_v c D r
  rw [qdot, h1, h2, h3, dot3]
  push_cast
  ring

theorem dot3_neg_left (a b : Z3) : dot3 (-a) b = -dot3 a b := by
  simp only [dot3, Prod.fst_neg, Prod.snd_neg]; ring

theorem mul_neg3 (c a : Z3) : c * -a = -(c * a) := mul_neg c a

namespace SparseData

variable (S : SparseData)

/-- The four streams, unreversed. -/
def streams (p : Fin S.k) : List Cand :=
  (S.prs p).map (fun x => mkCand S.c (S.np2 p) (S.reps.get p + x.row.l) true true x) ++
    (S.prs p).map (fun x => mkCand S.c (S.np2 p) (S.reps.get p - x.row.l) true false x) ++
    (S.prs p).map (fun x => mkCand S.c (S.np2 p) (-S.reps.get p + x.row.l) false true x) ++
    (S.prs p).map (fun x => mkCand S.c (S.np2 p) (-S.reps.get p - x.row.l) false false x)

theorem merged_perm (p : Fin S.k) : (S.merged p).Perm (S.streams p) := by
  unfold merged streams
  simp only
  refine (mergeF_perm _ _ _ _).trans ?_
  refine ((mergeF_perm _ _ _ _).append (mergeF_perm _ _ _ _)).trans ?_
  simp only [List.append_assoc, add3z_eq, sub3z_eq, neg3z_eq]
  exact List.Perm.append_left _ (List.Perm.append (List.reverse_perm _)
    (List.Perm.append_left _ (List.reverse_perm _)))

/-- The strain contribution of a candidate of the pair of `i` to `(i, j)`. -/
def sterm (i j : S.toSchur.Ix) (x : Cand) : ℚ :=
  gdot (phaseT i.1 (S.toSchur.rT i) (if x.s1 then S.toSchur.rT i else -S.toSchur.rT i))
      (phaseT j.1 (S.toSchur.rT j) x.q) * (dot3 x.pr.row.n (S.toSchur.bT j) : ℚ) *
    (beta x.pr i.2.2 : ℚ) / (2 * S.D * x.pr.row.δ)

variable {S}

theorem rowStrainT_eq' (i j : S.toSchur.Ix) (t : ℚ) (m0 : Z3) (w : Q3) (x : Z3) :
    S.toSchur.rowStrainT i j t m0 w x = -t / S.D *
      gdot (phaseT i.1 (S.toSchur.rT i) x) (phaseT j.1 (S.toSchur.rT j) (x - m0)) *
      (dot3 (S.c * m0) (S.toSchur.bT j) : ℚ) * qdot (S.toSchur.bT i) w := by
  unfold SchurData.rowStrainT
  split_ifs with h
  · rw [h]; simp
  · rfl

theorem beta_eq (i : S.toSchur.Ix) (np : Z3) (row : RowD) :
    beta (mkPR np (S.ax i.2.1 0) (S.ax i.2.1 1) row) i.2.2 = dot3 (S.toSchur.bT i) row.w := by
  obtain ⟨σ, p, a⟩ := i
  fin_cases a <;> simp only [beta, mkPR, dot3z_eq, S.ax_eq σ] <;> rfl

theorem sterm_row (i j : S.toSchur.Ix) (r : Z3 × Q3) (q : Z3) (s1 s2 : Bool) (Np : ℤ) (np : Z3) :
    S.sterm i j (mkCand S.c Np q s1 s2 (mkPR np (S.ax i.2.1 0) (S.ax i.2.1 1)
      (toRowD S.c S.D r))) =
      gdot (phaseT i.1 (S.toSchur.rT i) (if s1 then S.toSchur.rT i else -S.toSchur.rT i))
        (phaseT j.1 (S.toSchur.rT j) q) * (dot3 (S.c * r.1) (S.toSchur.bT j) : ℚ) *
        qdot (S.toSchur.bT i) r.2 / (2 * S.D) := by
  have hδ : ((toRowD S.c S.D r).δ : ℚ) ≠ 0 := by exact_mod_cast (toRowD_δ_pos S.c S.D r).ne'
  have hn : (toRowD S.c S.D r).n = S.c * r.1 := rfl
  rw [sterm]
  dsimp only [mkCand]
  rw [beta_eq, qdot_row S.c _ S.D]
  simp only [mkPR, hn]
  field_simp
  ring_nf

theorem strainT_streams (i j : S.toSchur.Ix) :
    S.toSchur.strainT i j = ((S.streams i.2.1).map (S.sterm i j)).sum := by
  unfold SchurData.strainT SchurData.strainRow
  rw [← List.sum_map_add]
  unfold streams prs rowsD
  simp only [List.map_append, List.sum_append, List.map_map]
  rw [← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  simp only [Function.comp_apply, sterm_row, rowStrainT_eq', if_true, Bool.false_eq_true,
    if_false, sub_neg_eq_add, mul_neg3, dot3_neg_left]
  have e : S.toSchur.rT i = S.reps.get i.2.1 := rfl
  have l : ∀ np b0 b1, (mkPR np b0 b1 (toRowD S.c S.D r)).row.l = r.1 := fun _ _ _ => rfl
  simp only [l]
  try simp only [e]
  push_cast
  ring

end SparseData


/-! ### The cross expansion -/

/-- The phase of a candidate's sign. -/
def eps (σ : Sector) (s1 : Bool) : ℚ × ℚ := if s1 then σ.phase else conjQ σ.phase

theorem phaseT_eq {σ : Sector} {r : Z3} (hr : r ≠ 0) (y : Z3) :
    phaseT σ r y = (if r = y then eps σ true else 0) + (if -r = y then eps σ false else 0) := by
  have hne : r ≠ -r := fun e => hr (by
    have : r + r = 0 := by nth_rewrite 2 [e]; exact add_neg_cancel r
    have h2 : (2 : ℤ) • r = 0 := by rw [two_zsmul]; exact this
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num))
  unfold phaseT eps
  by_cases h1 : y = r
  · subst h1
    simp [Ne.symm hne]
  · by_cases h2 : y = -r
    · subst h2
      simp [hne, Ne.symm hne]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

namespace SparseData

variable (S : SparseData)

/-- The cross contribution of a candidate to coordinate `i`. -/
def cterm (i : S.toSchur.Ix) (x : Cand) : Fin 3 → ℚ × ℚ :=
  fun a => ((comp (x.pr.ua i.2.2).1 a : ℚ) / (2 * x.pr.row.δ)) • eps i.1 x.s1

variable {S}

theorem ua_eq (i : S.toSchur.Ix) (np : Z3) (row : RowD) :
    (mkPR np (S.ax i.2.1 0) (S.ax i.2.1 1) row).ua i.2.2 =
      (smul3 (dot3 row.n (S.toSchur.bT i)) row.w + smul3 (dot3 (S.toSchur.bT i) row.w) row.n,
        dot3 np (smul3 (dot3 row.n (S.toSchur.bT i)) row.w +
          smul3 (dot3 (S.toSchur.bT i) row.w) row.n),
        dot3 row.n (smul3 (dot3 row.n (S.toSchur.bT i)) row.w +
          smul3 (dot3 (S.toSchur.bT i) row.w) row.n)) := by
  obtain ⟨σ, p, a⟩ := i
  fin_cases a <;> simp only [PR.ua, mkPR, dot3z_eq, add3z_eq, S.ax_eq σ] <;> rfl

theorem comp_smul3_add (s t : ℤ) (u v : Z3) (a : Fin 3) :
    comp (smul3 s u + smul3 t v) a = s * comp u a + t * comp v a := by
  fin_cases a <;> simp [comp, smul3, zmul_eq]

theorem Q3_vec_row (c : Z3) (D : ℕ) (r : Z3 × Q3) (a : Fin 3) :
    r.2.vec a = (comp (toRowD c D r).w a : ℚ) / (toRowD c D r).δ := by
  obtain ⟨h1, h2, h3⟩ := toRowD_v c D r
  fin_cases a
  · exact h1
  · exact h2
  · exact h3

theorem mode_comp (t : Z3) (a : Fin 3) : t.mode a = comp t a := by
  fin_cases a <;> rfl

/-- The cross amplitude `(n . b) v_a + (b . v) n_a` of row `r` for coordinate `i`. -/
def uq (i : S.toSchur.Ix) (r : Z3 × Q3) (a : Fin 3) : ℚ :=
  (dot3 (S.c * r.1) (S.toSchur.bT i) : ℚ) * r.2.vec a + qdot (S.toSchur.bT i) r.2 * (comp (S.c * r.1) a : ℚ)

theorem cterm_mk (i : S.toSchur.Ix) (r : Z3 × Q3) (q np : Z3) (Np : ℤ) (s1 s2 : Bool) :
    S.cterm i (mkCand S.c Np q s1 s2 (mkPR np (S.ax i.2.1 0) (S.ax i.2.1 1) (toRowD S.c S.D r))) =
      fun a => (S.uq i r a / 2) • eps i.1 s1 := by
  have hδ : ((toRowD S.c S.D r).δ : ℚ) ≠ 0 := by exact_mod_cast (toRowD_δ_pos S.c S.D r).ne'
  funext a
  simp only [cterm, mkCand]
  rw [ua_eq]
  simp only [comp_smul3_add, uq, Q3_vec_row S.c S.D r, qdot_row S.c _ S.D]
  congr 1
  have hn : (toRowD S.c S.D r).n = S.c * r.1 := rfl
  have hm : (mkPR np (S.ax i.2.1 0) (S.ax i.2.1 1) (toRowD S.c S.D r)).row = toRowD S.c S.D r := rfl
  simp only [hm, hn]
  push_cast
  field_simp

theorem rowCross_pair (i : S.toSchur.Ix) (hr : S.toSchur.rT i ≠ 0) (r : Z3 × Q3) (k : Z3) :
    S.toSchur.rowCrossT i (-1 / 2) r.1 r.2 k + S.toSchur.rowCrossT i (1 / 2) (-r.1) r.2 k =
      fun a => (S.uq i r a / 2) • ((if S.toSchur.rT i + r.1 = k then eps i.1 true else 0) +
        (if S.toSchur.rT i - r.1 = k then eps i.1 true else 0) +
        (if -S.toSchur.rT i + r.1 = k then eps i.1 false else 0) +
        (if -S.toSchur.rT i - r.1 = k then eps i.1 false else 0)) := by
  have c1 : ∀ y : Z3, (y = k - r.1) = (y + r.1 = k) := fun y => propext ⟨fun h => by rw [h]; abel,
    fun h => by rw [← h]; abel⟩
  have c2 : ∀ y : Z3, (y = k + r.1) = (y - r.1 = k) := fun y => propext ⟨fun h => by rw [h]; abel,
    fun h => by rw [← h]; abel⟩
  have c3 : ∀ y : Z3, (y = k - -r.1) = (y - r.1 = k) := fun y => by rw [sub_neg_eq_add, c2]
  have c4 : ∀ y : Z3, (y = k + -r.1) = (y + r.1 = k) := fun y => by rw [← sub_eq_add_neg, c1]
  funext a
  simp only [SchurData.rowCrossT, Pi.add_apply, phaseT_eq hr, c1, c2, c3, c4, mul_neg3,
    dot3_neg_left, uq, mode_comp]
  have hneg : ∀ t : Z3, comp (-t) a = -comp t a := fun t => by fin_cases a <;> rfl
  simp only [hneg]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, apply_ite Prod.fst, apply_ite Prod.snd, Prod.fst_zero, Prod.snd_zero] <;>
    push_cast <;> split_ifs <;> ring

theorem crossT_streams (i : S.toSchur.Ix) (hr : S.toSchur.rT i ≠ 0) (k : Z3) :
    S.toSchur.crossT i k = ((S.streams i.2.1).map fun x => if x.q = k then S.cterm i x else 0).sum := by
  unfold SchurData.crossT
  unfold streams prs rowsD
  simp only [List.map_append, List.sum_append, List.map_map]
  rw [← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [rowCross_pair i hr r k]
  simp only [Function.comp_apply, cterm_mk]
  have l : ∀ np b0 b1, (mkPR np b0 b1 (toRowD S.c S.D r)).row.l = r.1 := fun _ _ _ => rfl
  have e : S.toSchur.rT i = S.reps.get i.2.1 := rfl
  simp only [mkCand, l, e]
  funext a
  simp only [Pi.add_apply, smul_add]
  split_ifs <;> simp

/-! ### Transverse parts -/

theorem tp_add (n : Fin 3 → ℤ) (C C' : Fin 3 → ℚ × ℚ) :
    transversePart n (C + C') = transversePart n C + transversePart n C' := by
  funext a
  simp only [transversePart, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

theorem tp_zero (n : Fin 3 → ℤ) : transversePart n 0 = 0 := by
  funext a
  simp [transversePart]

theorem tp_sum {α : Type} (n : Fin 3 → ℤ) (l : List α) (F : α → Fin 3 → ℚ × ℚ) :
    transversePart n (l.map F).sum = (l.map fun x => transversePart n (F x)).sum := by
  induction l with
  | nil => simp [tp_zero]
  | cons x l ih => simp [tp_add, ih]

theorem tp_ite (n : Fin 3 → ℤ) (P : Prop) [Decidable P] (C : Fin 3 → ℚ × ℚ) :
    transversePart n (if P then C else 0) = if P then transversePart n C else 0 := by
  split_ifs
  · rfl
  · exact tp_zero n

theorem tp_smul (n : Fin 3 → ℤ) (y : Fin 3 → ℚ) (ε : ℚ × ℚ) :
    transversePart n (fun a => y a • ε) =
      fun a => (y a - (n a : ℚ) / (normSq n : ℚ) * ∑ b, (n b : ℚ) * y b) • ε := by
  funext a
  simp only [transversePart, smul_smul, ← Finset.sum_smul, sub_smul, mul_comm]

/-- The part of a Gaussian rational seen by sector `σ`: real (cosine) or imaginary (sine). -/
def part (σ : Sector) (x : ℚ × ℚ) : ℚ := match σ with
  | .cosine => x.1
  | .sine => x.2

theorem part_smul_eps (σ : Sector) (s1 : Bool) (z : ℚ) : part σ (z • eps σ s1) = z * sgnS σ s1 := by
  cases σ <;> cases s1 <;> simp [part, eps, sgnS, Sector.phase, conjQ]

theorem part_add (σ : Sector) (x y : ℚ × ℚ) : part σ (x + y) = part σ x + part σ y := by
  cases σ <;> rfl

theorem part_zero (σ : Sector) : part σ 0 = 0 := by cases σ <;> rfl

theorem part_sum {α : Type} (σ : Sector) (l : List α) (F : α → ℚ × ℚ) :
    part σ (l.map F).sum = (l.map fun x => part σ (F x)).sum := by
  induction l with
  | nil => simp [part_zero]
  | cons x l ih => simp [part_add, ih]

theorem list_sum_apply' {α : Type} (l : List α) (F : α → Fin 3 → ℚ × ℚ) (a : Fin 3) :
    (l.map F).sum a = (l.map fun x => F x a).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-! ### Candidates -/

/-- `t` or `-t`. -/
def sv (s : Bool) (t : Z3) : Z3 := if s then t else -t

theorem stream_mem {p : Fin S.k} {x : Cand} (hx : x ∈ S.streams p) :
    ∃ r ∈ S.rows, ∃ s1 s2 : Bool, x = mkCand S.c (S.np2 p) (sv s1 (S.reps.get p) + sv s2 r.1) s1 s2
      (mkPR (S.c * S.reps.get p) (S.ax p 0) (S.ax p 1) (toRowD S.c S.D r)) := by
  simp only [streams, prs, rowsD, List.map_map, List.mem_append, List.mem_map,
    Function.comp_apply] at hx
  rcases hx with ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
  · exact ⟨r, hr, true, true, by simp [sv]; rfl⟩
  · exact ⟨r, hr, true, false, by simp [sv, sub_eq_add_neg]; rfl⟩
  · exact ⟨r, hr, false, true, by simp [sv]; rfl⟩
  · exact ⟨r, hr, false, false, by simp [sv, sub_eq_add_neg]; rfl⟩

theorem sv_mul (c t : Z3) (s : Bool) : c * sv s t = sv s (c * t) := by
  cases s <;> simp [sv]

theorem dot3_sv_left (s : Bool) (a b : Z3) : dot3 (sv s a) b = sg s (dot3 a b) := by
  cases s <;> simp [sv, sg, dot3_neg_left, zneg_eq]

theorem dot3_add_left (a a' b : Z3) : dot3 (a + a') b = dot3 a b + dot3 a' b := by
  simp only [dot3, Prod.fst_add, Prod.snd_add]; ring

theorem dot3_comm (a b : Z3) : dot3 a b = dot3 b a := by
  simp only [dot3]; ring

theorem sg_mul_sg (s t : Bool) (x : ℤ) : sg s (sg t x) = sg (s == t) x := by
  cases s <;> cases t <;> simp [sg, zneg_eq]

theorem cand_N {p : Fin S.k} {x : Cand} (hx : x ∈ S.streams p) :
    x.N = dot3 (S.c * x.q) (S.c * x.q) := by
  obtain ⟨r, -, s1, s2, rfl⟩ := stream_mem hx
  cases s1 <;> cases s2 <;>
    simp only [mkCand, mkPR, toRowD, np2, nsqT, mulT_eq, sv, sg, dot3, Prod.fst_mul, Prod.snd_mul,
      zadd_eq, zmul_eq, zneg_eq, dot3z_eq,
      Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Bool.false_eq_true, if_true,
      if_false, beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true] <;>
    ring

theorem cand_t {p : Fin S.k} {x : Cand} (hx : x ∈ S.streams p) (a : Fin 2) :
    sg x.s1 (x.pr.ua a).2.1 + sg x.s2 (x.pr.ua a).2.2 = dot3 (S.c * x.q) (x.pr.ua a).1 := by
  obtain ⟨r, -, s1, s2, rfl⟩ := stream_mem hx
  simp only [mkCand]
  rw [mul_add, sv_mul, sv_mul, dot3_add_left, dot3_sv_left, dot3_sv_left]
  fin_cases a <;> simp only [PR.ua, mkPR, dot3z_eq, add3z_eq] <;> rfl

theorem cand_nq {p : Fin S.k} {x : Cand} (hx : x ∈ S.streams p) : x.nq = S.c * x.q := by
  obtain ⟨r, -, s1, s2, rfl⟩ := stream_mem hx
  exact mul3z_eq _ _

theorem cand_δ {p : Fin S.k} {x : Cand} (hx : x ∈ S.streams p) :
    0 < x.pr.row.δ ∧ x.pr.row.d4 = 4 * (S.D : ℤ) * x.pr.row.δ := by
  obtain ⟨r, -, s1, s2, rfl⟩ := stream_mem hx
  exact ⟨toRowD_δ_pos S.c S.D r, rfl⟩

/-- The exact projected cross value of a candidate on axis `a`, component `b`. -/
def cex (x : Cand) (a : Fin 2) (b : Fin 3) : ℚ :=
  ((x.N * comp (x.pr.ua a).1 b - comp x.nq b * (sg x.s1 (x.pr.ua a).2.1 + sg x.s2 (x.pr.ua a).2.2) :
    ℤ) : ℚ) / ((x.pr.row.d4 * x.N : ℤ) : ℚ)

theorem sum_fin3 (f : Fin 3 → ℚ) : ∑ b, f b = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem part_colT (i : S.toSchur.Ix) (hr : S.toSchur.rT i ≠ 0) (hD : 0 < S.D) (k : Z3)
    (hk : dot3 (S.c * k) (S.c * k) ≠ 0) (b : Fin 3) :
    part i.1 (S.toSchur.colT i k b) / (2 * S.D) =
      ((S.streams i.2.1).map fun x => if x.q = k then sgnS i.1 x.s1 * cex x i.2.2 b else 0).sum := by
  rw [SchurData.colT, crossT_streams i hr, tp_sum, list_sum_apply', part_sum, div_eq_mul_inv, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  rw [tp_ite]
  split_ifs with h
  · subst h
    have hN := cand_N hx
    have ht := cand_t hx i.2.2
    obtain ⟨hδ, hd4⟩ := cand_δ hx
    have hδ' : (x.pr.row.δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hD' : (S.D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hN' : (x.N : ℚ) ≠ 0 := by rw [hN]; exact_mod_cast hk
    rw [show S.cterm i x = fun a => ((comp (x.pr.ua i.2.2).1 a : ℚ) / (2 * x.pr.row.δ)) •
      eps i.1 x.s1 from rfl, tp_smul, part_smul_eps, cex, normSq_mode, ← hN, ht, hd4]
    have nq : x.nq = S.c * x.q := cand_nq hx
    rw [nq]
    simp only [sum_fin3, mode_comp, dot3]
    push_cast
    have e0 : comp (S.c * x.q) 0 = (S.c * x.q).1 := rfl
    have e1 : comp (S.c * x.q) 1 = (S.c * x.q).2.1 := rfl
    have e2 : comp (S.c * x.q) 2 = (S.c * x.q).2.2 := rfl
    have u0 : comp (x.pr.ua i.2.2).1 0 = (x.pr.ua i.2.2).1.1 := rfl
    have u1 : comp (x.pr.ua i.2.2).1 1 = (x.pr.ua i.2.2).1.2.1 := rfl
    have u2 : comp (x.pr.ua i.2.2).1 2 = (x.pr.ua i.2.2).1.2.2 := rfl
    rw [e0, e1, e2, u0, u1, u2]
    field_simp
    ring
  · simp [part_zero]

/-! ### Reality -/

theorem conjQ_add (x y : ℚ × ℚ) : conjQ (x + y) = conjQ x + conjQ y := by
  simp only [conjQ, Prod.fst_add, Prod.snd_add, neg_add, Prod.mk_add_mk]

theorem conjQ_zero : conjQ 0 = 0 := by simp [conjQ]

theorem conjQ_smul (q : ℚ) (x : ℚ × ℚ) : conjQ (q • x) = q • conjQ x := by
  simp [conjQ, mul_neg]

theorem conjQ_sub (x y : ℚ × ℚ) : conjQ (x - y) = conjQ x - conjQ y := by
  simp only [conjQ, Prod.fst_sub, Prod.snd_sub, neg_sub', Prod.mk_sub_mk]

theorem conjQ_ite (P : Prop) [Decidable P] (x : ℚ × ℚ) :
    conjQ (if P then x else 0) = if P then conjQ x else 0 := by
  split_ifs <;> simp [conjQ_zero]

theorem conjQ_eps (σ : Sector) (s : Bool) : conjQ (eps σ s) = eps σ (!s) := by
  cases σ <;> cases s <;> simp [eps, conjQ, Sector.phase]

theorem conjQ_listSum {α : Type} (l : List α) (F : α → ℚ × ℚ) :
    conjQ (l.map F).sum = (l.map fun x => conjQ (F x)).sum := by
  induction l with
  | nil => simp [conjQ_zero]
  | cons x l ih => simp [conjQ_add, ih]

theorem conjQ_finSum (F : Fin 3 → ℚ × ℚ) : conjQ (∑ b, F b) = ∑ b, conjQ (F b) := by
  simp [Fin.sum_univ_three, conjQ_add]

theorem crossT_neg (i : S.toSchur.Ix) (hr : S.toSchur.rT i ≠ 0) (k : Z3) (a : Fin 3) :
    S.toSchur.crossT i (-k) a = conjQ (S.toSchur.crossT i k a) := by
  unfold SchurData.crossT
  rw [list_sum_apply', list_sum_apply', conjQ_listSum]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [rowCross_pair i hr r (-k), rowCross_pair i hr r k]
  have c1 : (S.toSchur.rT i + r.1 = -k) = (-S.toSchur.rT i - r.1 = k) :=
    propext ⟨fun h => by rw [← neg_add', h, neg_neg], fun h => by rw [← h]; abel⟩
  have c2 : (S.toSchur.rT i - r.1 = -k) = (-S.toSchur.rT i + r.1 = k) :=
    propext ⟨fun h => by rw [← neg_neg k, ← h]; abel, fun h => by rw [← h]; abel⟩
  have c3 : (-S.toSchur.rT i + r.1 = -k) = (S.toSchur.rT i - r.1 = k) :=
    propext ⟨fun h => by rw [← neg_neg k, ← h]; abel, fun h => by rw [← h]; abel⟩
  have c4 : (-S.toSchur.rT i - r.1 = -k) = (S.toSchur.rT i + r.1 = k) :=
    propext ⟨fun h => by rw [← neg_neg k, ← h]; abel, fun h => by rw [← h]; abel⟩
  simp only [c1, c2, c3, c4, conjQ_smul, conjQ_add, conjQ_ite, conjQ_eps, Bool.not_true,
    Bool.not_false]
  congr 1
  abel

theorem colT_neg (i : S.toSchur.Ix) (hr : S.toSchur.rT i ≠ 0) (k : Z3) (b : Fin 3) :
    S.toSchur.colT i (-k) b = conjQ (S.toSchur.colT i k b) := by
  simp only [SchurData.colT, transversePart, conjQ_sub, conjQ_smul, conjQ_finSum, crossT_neg i hr,
    mul_neg3, Z3.mode_neg]
  have hn : normSq (-(S.c * k).mode) = normSq (S.c * k).mode := by
    simp [normSq, dotZ]
  rw [hn]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_div, neg_smul, Finset.sum_neg_distrib, smul_neg,
    neg_neg]

theorem gdot_conjQ (x y : ℚ × ℚ) : gdot (conjQ x) (conjQ y) = gdot x y := by
  simp [gdot, conjQ]

theorem gT_neg (i j : S.toSchur.Ix) (hi : S.toSchur.rT i ≠ 0) (hj : S.toSchur.rT j ≠ 0) (t : Z3) :
    S.toSchur.gT i j (-t) = S.toSchur.gT i j t := by
  simp only [SchurData.gT, colT_neg i hi, colT_neg j hj, gdot_conjQ]

/-! ### The high columns -/

variable (S) in
/-- The high candidates of all pairs. -/
def Tz : Finset Z3 :=
  ((S.reps.flatMap S.toSchur.cands).filter fun t => decide (S.Flo < S.toSchur.nsq t)).toFinset

variable (S) in
/-- The high columns as modes. -/
def Tset : Finset Mode := (Tz S).image Z3.mode

variable (S) in
/-- The positive high columns. -/
def Tp : Finset Z3 := (Tz S).filter fun t => Positive t.mode

theorem mem_cands_iff (p : Fin S.k) (t : Z3) :
    t ∈ S.toSchur.cands (S.reps.get p) ↔ ∃ x ∈ S.streams p, x.q = t := by
  simp only [SchurData.cands, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, streams,
    prs, rowsD, List.map_map, List.mem_append, List.mem_map, Function.comp_apply]
  constructor
  · rintro ⟨r, hr, h | h | h | h⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩)), h.symm⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩)), h.symm⟩
    · exact ⟨_, Or.inl (Or.inr ⟨r, hr, rfl⟩), h.symm⟩
    · exact ⟨_, Or.inr ⟨r, hr, rfl⟩, h.symm⟩
  · rintro ⟨x, ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩, rfl⟩
    · exact ⟨r, hr, Or.inl rfl⟩
    · exact ⟨r, hr, Or.inr (Or.inl rfl)⟩
    · exact ⟨r, hr, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨r, hr, Or.inr (Or.inr (Or.inr rfl))⟩

theorem mem_Tz {t : Z3} : t ∈ Tz S ↔ (∃ p : Fin S.k, ∃ x ∈ S.streams p, x.q = t) ∧
    S.Flo < S.toSchur.nsq t := by
  simp only [Tz, List.mem_toFinset, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r, hr, ht⟩, h⟩
    obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨⟨p, (mem_cands_iff p t).mp ht⟩, h⟩
  · rintro ⟨⟨p, hp⟩, h⟩
    exact ⟨⟨_, List.get_mem _ _, (mem_cands_iff p t).mpr hp⟩, h⟩

theorem nsq_cand {p : Fin S.k} {x : Cand} (hx : x ∈ S.streams p) : x.N = S.toSchur.nsq x.q :=
  cand_N hx

theorem columns_eq (hs : scalarsOk S.toSchur = true)
    (hgap : (List.finRange S.k).all S.gapOk = true) :
    crossColumns fixtureLengths (S.N : ℝ) (lowSupport S.toSchur.rp) (centreSupport S.toSchur.l) =
      Tset S := by
  have cutoff : (0 : ℝ) ≤ S.N := by exact_mod_cast (scalars_of hs).2.2.2.2.2.1
  have gapc : ∀ p : Fin S.k, ∀ x ∈ S.streams p, S.toSchur.nsq x.q ≤ S.Fhi ∨
      S.Flo < S.toSchur.nsq x.q := by
    intro p x hx
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hgap
    have := hgap p
    simp only [gapOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    have h := this x ((S.merged_perm p).mem_iff.mpr hx)
    rw [← nsq_cand hx]
    rcases h with h | h
    · left; have := (ltZ_iff S.Fhi x.N).not; simp_all
    · right; exact (ltZ_iff _ _).mp h
  rw [crossColumns_eq_filter (scaled_of hs) cutoff (low_of hs) (high_of hs)]
  · ext q
    rw [Finset.mem_filter, mem_crossSupport_iff, Tset, Finset.mem_image]
    constructor
    · rintro ⟨⟨r, hr, t, ht, rfl⟩, hq⟩
      obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hr
      refine ⟨t, mem_Tz.mpr ⟨⟨p, (mem_cands_iff p t).mp ht⟩, ?_⟩, rfl⟩
      rwa [nsq_mode] at hq
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨⟨p, x, hx, rfl⟩, h⟩ := mem_Tz.mp ht
      refine ⟨⟨_, List.get_mem _ _, x.q, (mem_cands_iff p _).mpr ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rwa [nsq_mode]
  · intro q hq
    obtain ⟨r, hr, t, ht, rfl⟩ := mem_crossSupport_iff.mp hq
    obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hr
    obtain ⟨x, hx, rfl⟩ := (mem_cands_iff p t).mp ht
    rw [nsq_mode]
    exact gapc p x hx

/-! ### The projected cross Gram on the positive columns -/

theorem cands_neg {p : Z3} {t : Z3} (h : t ∈ S.toSchur.cands p) : -t ∈ S.toSchur.cands p := by
  simp only [SchurData.cands, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  obtain ⟨r, hr, h | h | h | h⟩ := h <;> refine ⟨r, hr, ?_⟩ <;> subst h
  · right; right; right; abel
  · right; right; left; abel
  · right; left; abel
  · left; abel

theorem nsq_neg (t : Z3) : S.toSchur.nsq (-t) = S.toSchur.nsq t := by
  simp only [SchurData.nsq, mul_neg3, dot3_neg_left, dot3_comm _ (-(S.c * t)), neg_neg]

theorem Flo_nonneg (hs : scalarsOk S.toSchur = true) : 0 ≤ S.Flo := by
  have h := high_of hs
  by_contra! hneg
  have h1 : ((S.Flo : ℤ) : ℝ) + 1 ≤ 0 := by
    have : S.Flo + 1 ≤ 0 := by omega
    exact_mod_cast this
  nlinarith [sq_nonneg ((S.D : ℝ) * (S.N : ℝ)), sq_nonneg Real.pi]

theorem neg_mem_Tz {t : Z3} (ht : t ∈ Tz S) : -t ∈ Tz S := by
  simp only [Tz, List.mem_toFinset, List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at ht ⊢
  obtain ⟨⟨r, hr, h⟩, hh⟩ := ht
  exact ⟨⟨r, hr, cands_neg h⟩, by rw [nsq_neg]; exact hh⟩

theorem ne_zero_of_Tz (hs : scalarsOk S.toSchur = true) {t : Z3} (ht : t ∈ Tz S) : t ≠ 0 := by
  rintro rfl
  have := (mem_Tz.mp ht).2
  have h0 : S.toSchur.nsq 0 = 0 := by simp [SchurData.nsq, dot3]
  rw [h0] at this
  have := Flo_nonneg hs
  omega

theorem sum_Tz_split (hs : scalarsOk S.toSchur = true) (g : Z3 → ℚ) (hg : ∀ t, g (-t) = g t) :
    ∑ t ∈ Tz S, g t = 2 * ∑ t ∈ Tp S, g t := by
  rw [Tp, ← Finset.sum_filter_add_sum_filter_not (Tz S) (fun t => Positive t.mode), two_mul]
  congr 1
  refine Finset.sum_nbij' (fun t => -t) (fun t => -t) ?_ ?_ (fun t _ => neg_neg t)
    (fun t _ => neg_neg t) (fun t _ => (hg t).symm)
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨neg_mem_Tz ht'.1, ?_⟩
    rw [Z3.mode_neg]
    exact positive_neg ht'.2 (fun e => ne_zero_of_Tz hs ht'.1 (Z3.mode_eq_zero.mp e))
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨neg_mem_Tz ht'.1, ?_⟩
    rw [Z3.mode_neg]
    exact not_positive_neg ht'.2

theorem gT_part (i j : S.toSchur.Ix) (hij : i.1 = j.1) (t : Z3) :
    S.toSchur.gT i j t = ∑ b, part i.1 (S.toSchur.colT i t b) * part i.1 (S.toSchur.colT j t b) := by
  unfold SchurData.gT
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨σ, p, a⟩ := i
  obtain ⟨τ, p', a'⟩ := j
  simp only at hij
  subst hij
  cases σ
  · have h1 := S.toSchur.colT_part (.cosine, p, a) t Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun x => phaseT_snd_cos _ x) b
    have h2 := S.toSchur.colT_part (.cosine, p', a') t Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun x => phaseT_snd_cos _ x) b
    simp [gdot, part, h1, h2]
  · have h1 := S.toSchur.colT_part (.sine, p, a) t Prod.fst (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun x => phaseT_fst_sin _ x) b
    have h2 := S.toSchur.colT_part (.sine, p', a') t Prod.fst (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun x => phaseT_fst_sin _ x) b
    simp [gdot, part, h1, h2]

theorem proj_split (hs : scalarsOk S.toSchur = true) (adm : Admitted S.toSchur.rp)
    (i j : S.toSchur.Ix) (hij : i.1 = j.1) :
    projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp (Tset S) i j =
      2 * ∑ t ∈ Tp S, ∑ b, (part i.1 (S.toSchur.colT i t b) / (2 * S.D)) *
        (part i.1 (S.toSchur.colT j t b) / (2 * S.D)) := by
  have hD : (S.D : ℚ) ≠ 0 := by exact_mod_cast (scalars_of hs).1.ne'
  have hr : ∀ i : S.toSchur.Ix, S.toSchur.rT i ≠ 0 := fun i e =>
    adm.nonzero i.2.1 (by rw [SchurData.rp]; exact (Z3.mode_eq_zero).mpr e)
  simp only [projCrossQ, Matrix.of_apply, Tset]
  rw [Finset.sum_image (fun a _ b _ e => Z3.mode_injective e)]
  simp only [colT_eq]
  change 1 / (4 * (S.D : ℚ) ^ 2) * ∑ t ∈ Tz S, S.toSchur.gT i j t = _
  rw [sum_Tz_split hs _ (gT_neg i j (hr i) (hr j))]
  simp only [gT_part i j hij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  field_simp
  ring

/-! ### The floored cross factor -/

/-- Component `b` of axis `a` of a group value, additively. -/
def gvHom (a : Fin 2) (b : Fin 3) : (Z3 × Z3) × ℕ →+ ℤ where
  toFun v := comp (if a = 0 then v.1.1 else v.1.2) b
  map_zero' := by fin_cases b <;> split_ifs <;> rfl
  map_add' x y := by fin_cases b <;> split_ifs <;> rfl

/-- The count of a group value, additively. -/
def cntHom : (Z3 × Z3) × ℕ →+ ℕ where
  toFun v := v.2
  map_zero' := rfl
  map_add' _ _ := rfl

variable (S) in
/-- The positive high candidates of pair `p`. -/
def hp (p : Fin S.k) : List Cand := (S.merged p).filter fun x => S.high x && pos3 x.q

variable (S) in
/-- The floored cross factor of `(σ, p, a)` at column `t`, component `b`. -/
def Gt (σ : Sector) (p : Fin S.k) (a : Fin 2) (t : Z3) (b : Fin 3) : ℤ :=
  ((S.groups σ p).map fun g => if g.1 = t then comp (gv g a) b else 0).sum

variable (S) in
/-- The count of the group at column `t`. -/
def cnt (σ : Sector) (p : Fin S.k) (t : Z3) : ℕ :=
  ((S.groups σ p).map fun g => if g.1 = t then g.2.2 else 0).sum

theorem groups_sum_hom {M : Type*} [AddCommMonoid M] (σ : Sector) (p : Fin S.k) (t : Z3)
    (φ : (Z3 × Z3) × ℕ →+ M) :
    ((S.groups σ p).map fun g => if g.1 = t then φ g.2 else 0).sum =
      ((S.hp p).map fun x => if x.q = t then φ (cval σ sc0 x, 1) else 0).sum := by
  unfold groups
  change ((match S.hp p with
    | [] => []
    | x :: xs => groupsF σ sc0 (x.q, cval σ sc0 x, 1) xs).map fun g : Grp =>
      if g.1 = t then φ g.2 else 0).sum = _
  rcases S.hp p with _ | ⟨x, xs⟩
  · rfl
  · have h := congrArg φ (groupsF_sum σ sc0 t (x.q, cval σ sc0 x, 1) xs)
    rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map] at h
    simp only [Function.comp_def, apply_ite φ, map_zero] at h
    simp only [List.map_cons, List.sum_cons]
    rw [h]

theorem Gt_eq (σ : Sector) (p : Fin S.k) (a : Fin 2) (t : Z3) (b : Fin 3) :
    S.Gt σ p a t b = ((S.hp p).map fun x => if x.q = t then
      sgnS σ x.s1 * fl (sc0 * (x.N * comp (x.pr.ua a).1 b -
        comp x.nq b * (sg x.s1 (x.pr.ua a).2.1 + sg x.s2 (x.pr.ua a).2.2))) (x.pr.row.d4 * x.N)
      else 0).sum := by
  rw [Gt]
  have e : (fun g : Grp => if g.1 = t then comp (gv g a) b else 0) =
      fun g => if g.1 = t then gvHom a b g.2 else 0 := by
    funext g
    simp only [gvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gv]
  rw [e, groups_sum_hom]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  split_ifs
  · fin_cases a <;> fin_cases b <;>
      simp only [gvHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cval, cvalA, smul3, comp, zmul_eq,
        zsub_eq, zadd_eq] <;> rfl
  · rfl

theorem cnt_eq (σ : Sector) (p : Fin S.k) (t : Z3) :
    S.cnt σ p t = ((S.hp p).map fun x => if x.q = t then 1 else 0).sum := by
  have h := groups_sum_hom σ p t cntHom
  simpa [cntHom, cnt] using h

theorem list_sum_sub {α : Type} {M : Type*} [AddCommGroup M] (l : List α) (f g : α → M) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel

theorem list_abs_sum_le {α : Type} (l : List α) (f g : α → ℚ) (h : ∀ x ∈ l, |f x| ≤ g x) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem fl_bound (x d : ℤ) (hd : 0 < d) :
    (fl x d : ℚ) ≤ (x : ℚ) / d ∧ (x : ℚ) / d < fl x d + 1 := by
  rw [fl, zdiv_eq]
  have h1 := Int.ediv_mul_le x hd.ne'
  have h2 := Int.lt_ediv_add_one_mul_self x hd
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ hd']; exact_mod_cast h1
  · rw [div_lt_iff₀ hd']; exact_mod_cast h2

theorem ce_bound (x d : ℤ) (hd : 0 < d) :
    (x : ℚ) / d ≤ ce x d ∧ (ce x d : ℚ) < (x : ℚ) / d + 1 := by
  obtain ⟨a, b⟩ := fl_bound (-x) d hd
  simp only [fl, zdiv_eq] at a b
  simp only [ce, zneg_eq, zdiv_eq]
  push_cast at a b ⊢
  constructor <;> linarith [neg_div (d : ℚ) (x : ℚ)]

theorem sgnS_abs (σ : Sector) (s : Bool) : |(sgnS σ s : ℚ)| = 1 := by
  cases σ <;> cases s <;> simp [sgnS]

theorem mem_streams_of_merged {p : Fin S.k} {x : Cand} (hx : x ∈ S.merged p) : x ∈ S.streams p :=
  (S.merged_perm p).mem_iff.mp hx

theorem cross_err (hs : scalarsOk S.toSchur = true) (adm : Admitted S.toSchur.rp)
    (i : S.toSchur.Ix) {t : Z3} (ht : t ∈ Tp S) (b : Fin 3) :
    |(sc0 : ℚ) * (part i.1 (S.toSchur.colT i t b) / (2 * S.D)) -
      (S.Gt i.1 i.2.1 i.2.2 t b : ℚ)| ≤ (S.cnt i.1 i.2.1 t : ℚ) := by
  have hD := (scalars_of hs).1
  have hr : S.toSchur.rT i ≠ 0 := fun e =>
    adm.nonzero i.2.1 (by rw [SchurData.rp]; exact (Z3.mode_eq_zero).mpr e)
  obtain ⟨htz, hpos⟩ := Finset.mem_filter.mp ht
  have hhigh := (mem_Tz.mp htz).2
  have hF0 := Flo_nonneg hs
  have hk : dot3 (S.c * t) (S.c * t) ≠ 0 := by
    have : S.toSchur.nsq t = dot3 (S.c * t) (S.c * t) := rfl
    omega
  rw [part_colT i hr hD t hk b, ← ((S.merged_perm i.2.1).map _).sum_eq]
  have hz : ∀ x ∈ S.merged i.2.1, (S.high x && pos3 x.q) = false →
      (if x.q = t then (sgnS i.1 x.s1 : ℚ) * cex x i.2.2 b else 0) = 0 := by
    intro x hx hf
    rw [if_neg]
    rintro rfl
    have hN := nsq_cand (mem_streams_of_merged hx)
    have : S.high x = true := by rw [high, ltZ_iff, hN]; exact hhigh
    rw [this, (pos3_iff _).mpr hpos] at hf
    exact absurd hf (by decide)
  rw [← sum_filter_of_zero _ _ _ hz, Gt_eq, cnt_eq]
  simp only [SparseData.hp]
  rw [Int.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map, ← List.sum_map_mul_left,
    list_sum_sub]
  refine list_abs_sum_le _ _ _ fun x hx => ?_
  simp only [Function.comp_apply]
  split_ifs with h
  · subst h
    have hxm := (List.mem_filter.mp hx).1
    have hxs := mem_streams_of_merged hxm
    obtain ⟨hδ, hd4⟩ := cand_δ hxs
    have hN : 0 < x.N := by rw [nsq_cand hxs]; omega
    have hden : 0 < x.pr.row.d4 * x.N := by
      rw [hd4]; exact mul_pos (mul_pos (by norm_num) (by exact_mod_cast hD)) (by exact_mod_cast hδ)
        |>.trans_le le_rfl |> fun h => mul_pos h hN
    obtain ⟨f1, f2⟩ := fl_bound (sc0 * (x.N * comp (x.pr.ua i.2.2).1 b -
      comp x.nq b * (sg x.s1 (x.pr.ua i.2.2).2.1 + sg x.s2 (x.pr.ua i.2.2).2.2)))
      (x.pr.row.d4 * x.N) hden
    rw [cex]
    push_cast at f1 f2 ⊢
    have key : ∀ (g A B F : ℚ), |g| = 1 → F ≤ (sc0 : ℚ) * A / B → (sc0 : ℚ) * A / B < F + 1 →
        |(sc0 : ℚ) * (g * (A / B)) - g * F| ≤ 1 := by
      intro g A B F hg h1 h2
      rw [show (sc0 : ℚ) * (g * (A / B)) - g * F = g * ((sc0 : ℚ) * A / B - F) by ring, abs_mul, hg,
        one_mul, abs_le]
      constructor <;> linarith
    simpa using key _ _ _ _ (sgnS_abs _ _) f1 f2
  · simp

/-! ### Columns of the packed product -/

/-- Digit `j`, component `b` of a column entry `(pair, value)`. -/
def ephi (j : ℕ) (b : Fin 3) (e : ℕ × (Z3 × Z3)) : ℤ :=
  (if 2 * e.1 = j then comp e.2.1 b else 0) + (if 2 * e.1 + 1 = j then comp e.2.2 b else 0)

/-- Digit `j`, component `b` of a column. -/
def gcol (c : Col) (j : ℕ) (b : Fin 3) : ℤ := (c.2.map (ephi j b)).sum

theorem cols_sum (σ : Sector) (t : Z3) (j : ℕ) (b : Fin 3) :
    ((S.cols σ).map fun c => if c.1 = t then gcol c j b else 0).sum =
      ((S.global σ).map fun y => if y.2.1 = t then ephi j b (y.1, y.2.2.1) else 0).sum := by
  unfold cols
  rcases S.global σ with _ | ⟨x, xs⟩
  · rfl
  · simp only [gcol]
    rw [runsF_sum (ephi j b) t]
    simp

theorem global_sum {M : Type*} [AddCommMonoid M] (σ : Sector) (F : ℕ × Grp → M) :
    ((S.global σ).map F).sum =
      ((List.finRange S.k).map fun p => ((S.groups σ p).map fun g => F (p.1, g)).sum).sum := by
  unfold global
  rw [((mergeAll_perm _ _ _).map F).sum_eq, List.map_flatten, List.sum_flatten, List.map_map]
  simp [Function.comp_def, List.map_map]

theorem ephi_pair (p : Fin S.k) (a : Fin 2) (p' : Fin S.k) (b : Fin 3) (v : Z3 × Z3) :
    ephi (2 * p.1 + a.1) b (p'.1, v) = if p' = p then comp (if a = 0 then v.1 else v.2) b else 0 := by
  unfold ephi
  have hp := p.2
  have hp' := p'.2
  obtain ⟨a, ha⟩ := a
  by_cases e : p' = p
  · subst e
    interval_cases a <;> simp
  · have e' : p'.1 ≠ p.1 := fun h => e (Fin.ext h)
    rw [if_neg e, if_neg (by omega), if_neg (by omega), add_zero]

theorem cols_Gt (σ : Sector) (t : Z3) (p : Fin S.k) (a : Fin 2) (b : Fin 3) :
    ((S.cols σ).map fun c => if c.1 = t then gcol c (2 * p.1 + a.1) b else 0).sum =
      S.Gt σ p a t b := by
  rw [cols_sum, global_sum]
  simp only [ephi_pair]
  have e : ∀ (p' : Fin S.k) (g : Grp), (if g.1 = t then (if p' = p then
      comp (if a = 0 then g.2.1.1 else g.2.1.2) b else 0) else 0) =
      if p' = p then (if g.1 = t then comp (gv g a) b else 0) else 0 := by
    intro p' g
    by_cases h1 : g.1 = t <;> by_cases h2 : p' = p <;> simp [h1, h2, gv]
  simp only [e]
  have e2 : ∀ p' : Fin S.k, ((S.groups σ p').map fun g => if p' = p then
      (if g.1 = t then comp (gv g a) b else 0) else 0).sum =
      if p' = p then S.Gt σ p' a t b else 0 := by
    intro p'
    split_ifs with h
    · rfl
    · simp
  simp only [e2]
  rw [← Fin.sum_univ_def, Finset.sum_ite_eq']
  simp

/-! ### Unique keys -/

theorem sum_key_unique {α : Type} {M : Type*} [AddCommMonoid M] (key : α → Z3) :
    ∀ (l : List α), (l.Pairwise fun a b => lt3 (key a) (key b) = true) → ∀ (f : α → M) (x : α),
      x ∈ l → (l.map fun y => if key y = key x then f y else 0).sum = f x
  | [], _, _, _, hx => absurd hx List.not_mem_nil
  | y :: l, hl, f, x, hx => by
    have hl' := List.pairwise_cons.mp hl
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [if_pos rfl, sum_zero_of _ _ fun z hz => if_neg (Ne.symm (lt3_ne (hl'.1 z hz))), add_zero]
    · rw [if_neg (lt3_ne (hl'.1 x hx)), zero_add]
      exact sum_key_unique key l hl'.2 f x hx

theorem sum_key_le {α : Type} (key : α → Z3) (t : Z3) (h : α → ℕ) (M : ℕ) :
    ∀ (l : List α), (l.Pairwise fun a b => lt3 (key a) (key b) = true) → (∀ g ∈ l, h g ≤ M) →
      (l.map fun g => if key g = t then h g else 0).sum ≤ M
  | [], _, _ => by simp
  | y :: l, hl, hb => by
    have hl' := List.pairwise_cons.mp hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hy : key y = t
    · rw [if_pos hy, sum_zero_of _ _ fun z hz => if_neg (by
        rw [← hy]; exact Ne.symm (lt3_ne (hl'.1 z hz))), add_zero]
      exact hb y List.mem_cons_self
    · rw [if_neg hy, zero_add]
      exact sum_key_le key t h M l hl'.2 fun g hg => hb g (List.mem_cons_of_mem _ hg)

theorem abs_sum_key_le {α : Type} (key : α → Z3) (t : Z3) (h : α → ℤ) (M : ℕ) :
    ∀ (l : List α), (l.Pairwise fun a b => lt3 (key a) (key b) = true) →
      (∀ g ∈ l, (h g).natAbs ≤ M) → ((l.map fun g => if key g = t then h g else 0).sum).natAbs ≤ M
  | [], _, _ => by simp
  | y :: l, hl, hb => by
    have hl' := List.pairwise_cons.mp hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hy : key y = t
    · rw [if_pos hy, sum_zero_of _ _ fun z hz => if_neg (by
        rw [← hy]; exact Ne.symm (lt3_ne (hl'.1 z hz))), add_zero]
      exact hb y List.mem_cons_self
    · rw [if_neg hy, zero_add]
      exact abs_sum_key_le key t h M l hl'.2 fun g hg => hb g (List.mem_cons_of_mem _ hg)

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by unfold nmax; omega

theorem nmax_abs (u v : ℤ) : ((nmax u.natAbs v.natAbs : ℕ) : ℤ) = max |u| |v| := by
  rw [nmax_eq, Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]

theorem le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl nmax a ∧ ∀ x ∈ l, x ≤ l.foldl nmax a := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (nmax a y)
    refine ⟨(nmax_eq a y ▸ le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (nmax_eq a x ▸ le_max_right _ _).trans h1
    · exact h2 x hx

theorem le_max_of_mem (l : List ℕ) {x : ℕ} (hx : x ∈ l) : x ≤ l.foldl nmax 0 :=
  (le_foldl_max l 0).2 x hx

theorem comp_le_max3 (v : Z3) (b : Fin 3) : (comp v b).natAbs ≤ max3 v := by
  fin_cases b <;> simp [comp, max3, nmax_eq]

theorem mem_global {σ : Sector} {p : Fin S.k} {g : Grp} (hg : g ∈ S.groups σ p) :
    (p.1, g) ∈ S.global σ := by
  unfold global
  rw [(mergeAll_perm _ _ _).mem_iff, List.mem_flatten]
  exact ⟨_, List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩, List.mem_map.mpr ⟨g, hg, rfl⟩⟩

theorem gv_le_gmax {σ : Sector} {p : Fin S.k} {g : Grp} (hg : g ∈ S.groups σ p) (a : Fin 2)
    (b : Fin 3) : (comp (gv g a) b).natAbs ≤ S.gmax σ := by
  refine (comp_le_max3 _ b).trans ((?_ : max3 (gv g a) ≤ _).trans
    (le_max_of_mem _ (List.mem_map.mpr ⟨_, mem_global hg, rfl⟩)))
  rw [nmax_eq]
  fin_cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-! ### Packs -/

theorem global_mem {σ : Sector} {y : ℕ × Grp} (hy : y ∈ S.global σ) :
    ∃ p : Fin S.k, ∃ g ∈ S.groups σ p, y = (p.1, g) := by
  unfold global at hy
  rw [(mergeAll_perm _ _ _).mem_iff, List.mem_flatten] at hy
  obtain ⟨l, hl, hy⟩ := hy
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hl
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
  exact ⟨p, g, hg, rfl⟩

theorem cols_entry {σ : Sector} {c : Col} (hc : c ∈ S.cols σ) {e : ℕ × (Z3 × Z3)} (he : e ∈ c.2) :
    e.1 < S.k := by
  unfold cols at hc
  revert hc
  rcases hg : S.global σ with _ | ⟨x, xs⟩
  · simp
  · intro hc
    have hx : x ∈ S.global σ := by rw [hg]; exact List.mem_cons_self
    rcases runsF_entry _ xs c hc e he with h | ⟨y, hy, rfl⟩
    · simp only [List.mem_singleton] at h
      subst h
      obtain ⟨p, g, -, rfl⟩ := global_mem hx
      exact p.2
    · have hy' : y ∈ S.global σ := by rw [hg]; exact List.mem_cons_of_mem _ hy
      obtain ⟨p, g, -, rfl⟩ := global_mem hy'
      exact p.2

theorem sum_range_ite_pow (n m : ℕ) (hm : m < n) (v : ℤ) (X : ℕ) :
    ∑ j ∈ Finset.range n, (if m = j then v else 0) * ((X : ℤ) ^ j) = v * (X : ℤ) ^ m := by
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_range.mpr hm) h

theorem list_range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem list_finset_comm {α ι : Type} {M : Type*} [AddCommMonoid M] (l : List α) (s : Finset ι)
    (f : α → ι → M) : (l.map fun e => ∑ j ∈ s, f e j).sum = ∑ j ∈ s, (l.map fun e => f e j).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Finset.sum_add_distrib]

theorem entry_expand (n : ℕ) (X : ℕ) (b : Fin 3) (e : ℕ × (Z3 × Z3)) (he : 2 * e.1 + 1 < n) :
    comp e.2.1 b * ((X ^ (2 * e.1) : ℕ) : ℤ) + comp e.2.2 b * ((X ^ (2 * e.1 + 1) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range n, ephi j b e * (X : ℤ) ^ j := by
  simp only [ephi, add_mul, Finset.sum_add_distrib]
  rw [sum_range_ite_pow n _ (by omega), sum_range_ite_pow n _ he]
  push_cast
  ring

theorem pack_int (σ : Sector) {c : Col} (hc : c ∈ S.cols σ) (b : Fin 3) :
    (S.oall σ : ℤ) + (c.2.map fun e => comp e.2.1 b * ((S.X σ ^ (2 * e.1) : ℕ) : ℤ) +
      comp e.2.2 b * ((S.X σ ^ (2 * e.1 + 1) : ℕ) : ℤ)).sum =
      ∑ j ∈ Finset.range (2 * S.k), (gcol c j b + S.gmax σ) * (S.X σ : ℤ) ^ j := by
  have h1 : (c.2.map fun e => comp e.2.1 b * ((S.X σ ^ (2 * e.1) : ℕ) : ℤ) +
      comp e.2.2 b * ((S.X σ ^ (2 * e.1 + 1) : ℕ) : ℤ)) =
      c.2.map fun e => ∑ j ∈ Finset.range (2 * S.k), ephi j b e * (S.X σ : ℤ) ^ j :=
    List.map_congr_left fun e he => entry_expand _ _ b e (by have := cols_entry hc he; omega)
  rw [h1, list_finset_comm, oall, Nat.cast_list_sum, List.map_map, list_range_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, gcol]
  push_cast
  rw [List.sum_map_mul_right]
  ring

/-! ### Digits -/

/-- The shape facts a sector check provides. -/
structure Shape (S : SparseData) (σ : Sector) : Prop where
  groups : ∀ p : Fin S.k, (S.groups σ p).Pairwise fun a b => lt3 a.1 b.1 = true
  small : ∀ p : Fin S.k, ∀ g ∈ S.groups σ p, g.2.2 ≤ 2
  low : ∀ p : Fin S.k, (S.low p).Pairwise fun a b => ¬lt3 b.q a.q = true
  cols : (S.cols σ).Pairwise fun a b => lt3 a.1 b.1 = true
  sreps : S.sreps.Pairwise fun a b => lt3 a.1 b.1 = true

theorem shape_of {σ : Sector} (h : S.shapeOk σ = true) : Shape S σ := by
  simp only [shapeOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨⟨hp, hc⟩, hs⟩ := h
  exact ⟨fun p => strict_pairwise _ _ (hp p).1.1, fun p => (hp p).1.2,
    fun p => nondec_pairwise _ _ (hp p).2, strict_pairwise _ _ hc, strict_pairwise _ _ hs⟩

theorem Gt_le {σ : Sector} (sh : Shape S σ) (p : Fin S.k) (a : Fin 2) (t : Z3) (b : Fin 3) :
    (S.Gt σ p a t b).natAbs ≤ S.gmax σ :=
  abs_sum_key_le (fun g : Grp => g.1) t (fun g => comp (gv g a) b) _ _ (sh.groups p)
    fun _ hg => gv_le_gmax hg a b

theorem cnt_le {σ : Sector} (sh : Shape S σ) (p : Fin S.k) (t : Z3) : S.cnt σ p t ≤ 2 :=
  sum_key_le (fun g : Grp => g.1) t (fun g => g.2.2) 2 _ (sh.groups p) (sh.small p)

theorem gcol_le {σ : Sector} (sh : Shape S σ) {c : Col} (hc : c ∈ S.cols σ) {j : ℕ}
    (hj : j < 2 * S.k) (b : Fin 3) : (gcol c j b).natAbs ≤ S.gmax σ := by
  have e := sum_key_unique (fun c : Col => c.1) _ sh.cols (fun c => gcol c j b) c hc
  have hj' : j / 2 < S.k := by omega
  have := cols_Gt σ c.1 ⟨j / 2, hj'⟩ ⟨j % 2, Nat.mod_lt _ (by norm_num)⟩ b
  simp only [show 2 * (j / 2) + j % 2 = j by omega] at this
  rw [← e, this]
  exact Gt_le sh _ _ _ _

theorem pack_nat (σ : Sector) (sh : Shape S σ) {c : Col} (hc : c ∈ S.cols σ) (b : Fin 3) :
    S.pack σ c b = ∑ j ∈ Finset.range (2 * S.k), (gcol c j b + S.gmax σ).toNat * S.X σ ^ j := by
  have hnn : ∀ j ∈ Finset.range (2 * S.k), 0 ≤ gcol c j b + S.gmax σ := fun j hj => by
    have := gcol_le sh hc (Finset.mem_range.mp hj) b
    omega
  have key : ((S.pack σ c b : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (2 * S.k), (gcol c j b + S.gmax σ) * (S.X σ : ℤ) ^ j := by
    rw [pack, pack_int σ hc b, Int.toNat_of_nonneg (Finset.sum_nonneg fun j hj =>
      mul_nonneg (hnn j hj) (by positivity))]
  have key2 : ((∑ j ∈ Finset.range (2 * S.k), (gcol c j b + S.gmax σ).toNat * S.X σ ^ j : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (2 * S.k), (gcol c j b + S.gmax σ) * (S.X σ : ℤ) ^ j := by
    push_cast
    exact Finset.sum_congr rfl fun j hj => by rw [Int.toNat_of_nonneg (hnn j hj)]
  exact_mod_cast key.trans key2.symm

theorem joinF_mem {α β : Type} (kx : α → Z3) (ky : β → Z3) :
    ∀ (n : ℕ) (xs : List α) (ys : List β) (m : α × β), m ∈ joinF kx ky n xs ys → m.1 ∈ xs ∧ m.2 ∈ ys
  | 0, _, _, m, h => by simp [joinF] at h
  | _ + 1, [], _, m, h => by simp [joinF] at h
  | _ + 1, _ :: _, [], m, h => by simp [joinF] at h
  | n + 1, x :: xs, y :: ys, m, h => by
    unfold joinF at h
    split_ifs at h
    · obtain ⟨h1, h2⟩ := joinF_mem kx ky n xs (y :: ys) m h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := joinF_mem kx ky n (x :: xs) ys m h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := joinF_mem kx ky n xs (y :: ys) m h
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem hitsJ_mem {σ : Sector} {p : Fin S.k} {m : Grp × Col} (hm : m ∈ S.hitsJ σ p) :
    m.1 ∈ S.groups σ p ∧ m.2 ∈ S.cols σ := joinF_mem _ _ _ _ _ m hm

variable (S) in
/-- Digit `j` of the positive accumulator of `(p, a)`. -/
def dP (σ : Sector) (p : Fin S.k) (a : Fin 2) (j : ℕ) : ℕ :=
  ((S.hitsJ σ p).map fun m => ∑ b, pos (comp (gv m.1 a) b) * (gcol m.2 j b + S.gmax σ).toNat).sum

variable (S) in
/-- Digit `j` of the negative accumulator of `(p, a)`. -/
def dN (σ : Sector) (p : Fin S.k) (a : Fin 2) (j : ℕ) : ℕ :=
  ((S.hitsJ σ p).map fun m => ∑ b, neg (comp (gv m.1 a) b) * (gcol m.2 j b + S.gmax σ).toNat).sum

theorem sum_list_mul_pow {α : Type} (L : List α) (s : Finset ℕ) (F : α → ℕ → ℕ) (Y : ℕ → ℕ) :
    ∑ j ∈ s, (L.map fun m => F m j).sum * Y j = (L.map fun m => ∑ j ∈ s, F m j * Y j).sum := by
  rw [list_finset_comm]
  exact Finset.sum_congr rfl fun j _ => (List.sum_map_mul_right ..).symm

theorem accP_eq {σ : Sector} (sh : Shape S σ) (p : Fin S.k) (a : Fin 2) :
    S.accP σ p a = ∑ j ∈ Finset.range (2 * S.k), S.dP σ p a j * S.X σ ^ j := by
  unfold accP dP
  rw [sum_list_mul_pow]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hc := (hitsJ_mem hm).2
  rw [pack_nat σ sh hc 0, pack_nat σ sh hc 1, pack_nat σ sh hc 2, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_three]
  ring

theorem accN_eq {σ : Sector} (sh : Shape S σ) (p : Fin S.k) (a : Fin 2) :
    S.accN σ p a = ∑ j ∈ Finset.range (2 * S.k), S.dN σ p a j * S.X σ ^ j := by
  unfold accN dN
  rw [sum_list_mul_pow]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hc := (hitsJ_mem hm).2
  rw [pack_nat σ sh hc 0, pack_nat σ sh hc 1, pack_nat σ sh hc 2, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_three]
  ring

theorem matched_le {σ : Sector} (sh : Shape S σ) (p : Fin S.k) (h : Grp → ℕ) :
    ((S.hitsJ σ p).map fun m => h m.1).sum ≤ ((S.groups σ p).map h).sum := by
  unfold hitsJ
  rw [joinF_sum (fun g : Grp => g.1) (fun c : Col => c.1) (fun m => h m.1) _ _ _ le_rfl
    (pairwise_le_of_strict (sh.groups p)) sh.cols]
  refine List.sum_le_sum fun g _ => ?_
  have := sum_key_le (fun c : Col => c.1) g.1 (fun _ => h g) (h g) _ sh.cols fun _ _ => le_rfl
  simpa [eq_comm] using this

theorem rho_le_max (σ : Sector) (p : Fin S.k) (a : Fin 2) : S.rho σ p a ≤ S.rhoMax σ := by
  refine le_trans ?_ (le_max_of_mem _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩))
  rw [nmax_eq]
  fin_cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem pos_le (z : ℤ) : pos z ≤ z.natAbs := by unfold pos; omega

theorem neg_le (z : ℤ) : neg z ≤ z.natAbs := by unfold neg; omega

theorem sum_abs3 (v : Z3) : ∑ b, (comp v b).natAbs = abs3 v := by
  simp [Fin.sum_univ_three, comp, abs3]

theorem dP_lt {σ : Sector} (sh : Shape S σ) (p : Fin S.k) (a : Fin 2) {j : ℕ} (hj : j < 2 * S.k) :
    S.dP σ p a j < S.X σ ∧ S.dN σ p a j < S.X σ := by
  have hX : 2 * S.rhoMax σ * S.gmax σ < S.X σ := Nat.lt_log2_self.trans_le (Nat.le_add_right _ _)
  have term : ∀ m ∈ S.hitsJ σ p, ∀ f : ℤ → ℕ, (∀ z, f z ≤ z.natAbs) →
      ∑ b, f (comp (gv m.1 a) b) * (gcol m.2 j b + S.gmax σ).toNat ≤
        2 * S.gmax σ * abs3 (gv m.1 a) := by
    intro m hm f hf
    rw [← sum_abs3, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have := gcol_le sh (hitsJ_mem hm).2 hj b
    calc f (comp (gv m.1 a) b) * (gcol m.2 j b + S.gmax σ).toNat
        ≤ (comp (gv m.1 a) b).natAbs * (2 * S.gmax σ) := Nat.mul_le_mul (hf _) (by omega)
      _ = _ := by ring
  have bound : ∀ f : ℤ → ℕ, (∀ z, f z ≤ z.natAbs) →
      ((S.hitsJ σ p).map fun m => ∑ b, f (comp (gv m.1 a) b) *
        (gcol m.2 j b + S.gmax σ).toNat).sum < S.X σ := by
    intro f hf
    calc _ ≤ ((S.hitsJ σ p).map fun m => 2 * S.gmax σ * abs3 (gv m.1 a)).sum :=
          List.sum_le_sum fun m hm => term m hm f hf
      _ = 2 * S.gmax σ * ((S.hitsJ σ p).map fun m => abs3 (gv m.1 a)).sum := by
          rw [List.sum_map_mul_left]
      _ ≤ 2 * S.gmax σ * S.rhoMax σ := Nat.mul_le_mul_left _
          ((matched_le sh p fun g => abs3 (gv g a)).trans (rho_le_max σ p a))
      _ < S.X σ := by linarith
  exact ⟨bound pos pos_le, bound neg neg_le⟩

theorem group_key_mem {σ : Sector} {p : Fin S.k} {g : Grp} (hg : g ∈ S.groups σ p) : g.1 ∈ Tp S := by
  have hx : ∃ x ∈ S.hp p, x.q = g.1 := by
    unfold groups at hg
    change g ∈ (match S.hp p with
      | [] => []
      | x :: xs => groupsF σ sc0 (x.q, cval σ sc0 x, 1) xs) at hg
    revert hg
    rcases S.hp p with _ | ⟨x, xs⟩
    · simp
    · intro hg
      rcases groupsF_key σ sc0 _ xs g hg with h | ⟨y, hy, h⟩
      · exact ⟨x, List.mem_cons_self, h.symm⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
  obtain ⟨x, hx, hxq⟩ := hx
  rw [← hxq]
  obtain ⟨hxm, hf⟩ := List.mem_filter.mp hx
  simp only [Bool.and_eq_true] at hf
  have hxs := mem_streams_of_merged hxm
  refine Finset.mem_filter.mpr ⟨mem_Tz.mpr ⟨⟨p, x, hxs, rfl⟩, ?_⟩, (pos3_iff _).mp hf.2⟩
  rw [← nsq_cand hxs]
  exact (ltZ_iff _ _).mp hf.1

theorem pos_sub_neg (z : ℤ) : (pos z : ℤ) - neg z = z := by unfold pos neg; omega

theorem gram_eq {σ : Sector} (sh : Shape S σ) (p : Fin S.k) (a : Fin 2) (p' : Fin S.k) (a' : Fin 2) :
    ((S.accP σ p a / S.X σ ^ (2 * p'.1 + a'.1) % S.X σ : ℕ) : ℤ) -
      ((S.accN σ p a / S.X σ ^ (2 * p'.1 + a'.1) % S.X σ : ℕ) : ℤ) - (S.gmax σ : ℤ) * S.msum σ p a =
      ∑ t ∈ Tp S, ∑ b, S.Gt σ p a t b * S.Gt σ p' a' t b := by
  have hj : 2 * p'.1 + a'.1 < 2 * S.k := by have := p'.2; have := a'.2; omega
  have hX : 0 < S.X σ := by unfold X; positivity
  rw [accP_eq sh, accN_eq sh, digit_sum hX _ _ _ (fun j hj => (dP_lt sh p a hj).1) hj,
    digit_sum hX _ _ _ (fun j hj => (dP_lt sh p a hj).2) hj]
  set j := 2 * p'.1 + a'.1
  have e1 : ((S.dP σ p a j : ℕ) : ℤ) - ((S.dN σ p a j : ℕ) : ℤ) - (S.gmax σ : ℤ) * S.msum σ p a =
      ((S.hitsJ σ p).map fun m => ∑ b, comp (gv m.1 a) b * gcol m.2 j b).sum := by
    simp only [dP, dN, msum, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_sum,
      Nat.cast_mul]
    rw [list_sum_sub, ← List.sum_map_mul_left, list_sum_sub]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have hc := (hitsJ_mem hm).2
    simp only [Fin.sum_univ_three]
    have h0 := gcol_le sh hc hj 0
    have h1 := gcol_le sh hc hj 1
    have h2 := gcol_le sh hc hj 2
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    have q0 := pos_sub_neg (comp (gv m.1 a) 0)
    have q1 := pos_sub_neg (comp (gv m.1 a) 1)
    have q2 := pos_sub_neg (comp (gv m.1 a) 2)
    linear_combination (gcol m.2 j 0 + S.gmax σ) * q0 + (gcol m.2 j 1 + S.gmax σ) * q1 +
      (gcol m.2 j 2 + S.gmax σ) * q2
  rw [e1]
  unfold hitsJ
  rw [joinF_sum (fun g : Grp => g.1) (fun c : Col => c.1)
    (fun m => ∑ b, comp (gv m.1 a) b * gcol m.2 j b) _ _ _ le_rfl
    (pairwise_le_of_strict (sh.groups p)) sh.cols]
  have lhs : ∀ g : Grp, ((S.cols σ).map fun c => if g.1 = c.1 then
      ∑ b, comp (gv (g, c).1 a) b * gcol (g, c).2 j b else 0).sum =
      ∑ b, comp (gv g a) b * S.Gt σ p' a' g.1 b := by
    intro g
    have e : ∀ c : Col, (if g.1 = c.1 then ∑ b, comp (gv (g, c).1 a) b * gcol (g, c).2 j b else 0) =
        ∑ b, comp (gv g a) b * (if c.1 = g.1 then gcol c j b else 0) := by
      intro c
      by_cases h : g.1 = c.1
      · simp [h]
      · simp [h, Ne.symm h]
    simp only [e]
    rw [list_finset_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [List.sum_map_mul_left, cols_Gt]
  simp only [lhs]
  have rhs : ∀ t b, S.Gt σ p a t b * S.Gt σ p' a' t b = ((S.groups σ p).map fun g =>
      if g.1 = t then comp (gv g a) b * S.Gt σ p' a' g.1 b else 0).sum := by
    intro t b
    rw [Gt, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
    split_ifs with h
    · rw [h]
    · simp
  simp only [rhs]
  rw [Finset.sum_comm]
  have e3 : ∀ g ∈ S.groups σ p, ∑ b, comp (gv g a) b * S.Gt σ p' a' g.1 b =
      ∑ b, ∑ t ∈ Tp S, (if g.1 = t then comp (gv g a) b * S.Gt σ p' a' g.1 b else 0) := by
    intro g hg
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq (Tp S) g.1, if_pos (group_key_mem hg)]
  rw [List.map_congr_left e3, list_finset_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [list_finset_comm]

/-! ### The cross enclosure -/

theorem sum_Tp_key_le (g : Grp) : ∑ t ∈ Tp S, (if g.1 = t then (1 : ℚ) else 0) ≤ 1 := by
  rw [Finset.sum_ite_eq]
  split_ifs <;> norm_num

theorem rho_bound (σ : Sector) (p : Fin S.k) (a : Fin 2) :
    ∑ t ∈ Tp S, ∑ b, |(S.Gt σ p a t b : ℚ)| ≤ S.rho σ p a := by
  calc ∑ t ∈ Tp S, ∑ b, |(S.Gt σ p a t b : ℚ)|
      ≤ ∑ t ∈ Tp S, ∑ b, ((S.groups σ p).map fun g =>
          if g.1 = t then |(comp (gv g a) b : ℚ)| else 0).sum := by
        refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun b _ => ?_
        rw [Gt, Int.cast_list_sum, List.map_map]
        refine list_abs_sum_le _ _ _ fun g _ => ?_
        simp only [Function.comp_apply]
        split_ifs <;> simp
    _ = ((S.groups σ p).map fun g => ∑ b, ∑ t ∈ Tp S,
          (if g.1 = t then |(comp (gv g a) b : ℚ)| else 0)).sum := by
        rw [list_finset_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (list_finset_comm _ _ _).symm
    _ ≤ ((S.groups σ p).map fun g => ∑ b, |(comp (gv g a) b : ℚ)|).sum := by
        refine List.sum_le_sum fun g _ => Finset.sum_le_sum fun b _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
    _ = S.rho σ p a := by
        rw [rho, Nat.cast_list_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
        simp only [Function.comp_apply, ← sum_abs3, Nat.cast_sum, Int.cast_abs, Nat.cast_natAbs]

theorem cnt_bound (σ : Sector) (p : Fin S.k) :
    ∑ t ∈ Tp S, (S.cnt σ p t : ℚ) ≤ S.hcount σ p := by
  calc ∑ t ∈ Tp S, (S.cnt σ p t : ℚ)
      = ((S.groups σ p).map fun g => (g.2.2 : ℚ) *
          ∑ t ∈ Tp S, (if g.1 = t then (1 : ℚ) else 0)).sum := by
        simp only [cnt, Nat.cast_list_sum, List.map_map, Finset.mul_sum]
        rw [← list_finset_comm]
        refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Function.comp_apply]
        split_ifs <;> simp
    _ ≤ ((S.groups σ p).map fun g => (g.2.2 : ℚ)).sum :=
        List.sum_le_sum fun g _ => mul_le_of_le_one_right (by positivity) (sum_Tp_key_le g)
    _ = S.hcount σ p := by rw [hcount, Nat.cast_list_sum, List.map_map]; rfl

theorem prod_err (a b A B ea eb : ℚ) (ha : |a - A| ≤ ea) (hb : |b - B| ≤ eb) (heb : eb ≤ 2)
    (hea : ea ≤ 2) (hea0 : 0 ≤ ea) :
    |a * b - A * B| ≤ 2 * |A| + 2 * |B| + 2 * ea := by
  have e : a * b - A * B = A * (b - B) + (a - A) * B + (a - A) * (b - B) := by ring
  rw [e]
  have h1 : |A * (b - B)| ≤ 2 * |A| := by
    rw [abs_mul]; nlinarith [abs_nonneg A, abs_nonneg (b - B)]
  have h2 : |(a - A) * B| ≤ 2 * |B| := by
    rw [abs_mul]; nlinarith [abs_nonneg B, abs_nonneg (a - A)]
  have h3 : |(a - A) * (b - B)| ≤ 2 * ea := by
    rw [abs_mul]; nlinarith [abs_nonneg (a - A), abs_nonneg (b - B)]
  calc _ ≤ |A * (b - B)| + |(a - A) * B| + |(a - A) * (b - B)| := abs_add_three _ _ _
    _ ≤ _ := by linarith

theorem cross_encl (hs : scalarsOk S.toSchur = true) (adm : Admitted S.toSchur.rp)
    {σ : Sector} (sh : Shape S σ) (i j : S.toSchur.Ix) (hi : i.1 = σ) (hj : j.1 = σ) :
    |((sc0 : ℚ) * sc0) * projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp
        (Tset S) i j - 2 * ∑ t ∈ Tp S, ∑ b, (S.Gt σ i.2.1 i.2.2 t b * S.Gt σ j.2.1 j.2.2 t b : ℤ)| ≤
      2 * (2 * S.rho σ i.2.1 i.2.2 + 2 * S.rho σ j.2.1 j.2.2 + 6 * S.hcount σ i.2.1) := by
  subst hi
  rw [proj_split hs adm i j hj.symm]
  have eq : ((sc0 : ℚ) * sc0) * (2 * ∑ t ∈ Tp S, ∑ b, part i.1 (S.toSchur.colT i t b) / (2 * S.D) *
      (part i.1 (S.toSchur.colT j t b) / (2 * S.D))) -
      2 * ((∑ t ∈ Tp S, ∑ b, S.Gt i.1 i.2.1 i.2.2 t b * S.Gt i.1 j.2.1 j.2.2 t b : ℤ) : ℚ) =
      2 * ∑ t ∈ Tp S, ∑ b, (((sc0 : ℚ) * sc0) * (part i.1 (S.toSchur.colT i t b) / (2 * S.D) *
        (part i.1 (S.toSchur.colT j t b) / (2 * S.D))) -
        (S.Gt i.1 i.2.1 i.2.2 t b : ℚ) * S.Gt i.1 j.2.1 j.2.2 t b) := by
    push_cast
    rw [mul_left_comm, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [eq, abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hj' : j.1 = i.1 := hj
  have term : ∀ t ∈ Tp S, ∀ b, |((sc0 : ℚ) * sc0) *
      ((part i.1 (S.toSchur.colT i t b) / (2 * S.D)) * (part i.1 (S.toSchur.colT j t b) / (2 * S.D)))
      - (S.Gt i.1 i.2.1 i.2.2 t b : ℚ) * S.Gt i.1 j.2.1 j.2.2 t b| ≤
      2 * |(S.Gt i.1 i.2.1 i.2.2 t b : ℚ)| + 2 * |(S.Gt i.1 j.2.1 j.2.2 t b : ℚ)| +
        2 * S.cnt i.1 i.2.1 t := by
    intro t ht b
    have e1 := cross_err hs adm i ht b
    have e2 := cross_err hs adm j ht b
    rw [hj'] at e2
    have c1 := cnt_le sh i.2.1 t
    have c2 := cnt_le sh j.2.1 t
    rw [show ∀ x y : ℚ, ((sc0 : ℚ) * sc0) * (x * y) = ((sc0 : ℚ) * x) * ((sc0 : ℚ) * y)
      from fun x y => by ring]
    exact prod_err _ _ _ _ _ _ e1 e2 (by exact_mod_cast c2) (by exact_mod_cast c1) (by positivity)
  have r1 := rho_bound (S := S) i.1 i.2.1 i.2.2
  have r2 := rho_bound (S := S) i.1 j.2.1 j.2.2
  have r3 := cnt_bound (S := S) i.1 i.2.1
  calc _ ≤ ∑ t ∈ Tp S, ∑ b, |((sc0 : ℚ) * sc0) * (part i.1 (S.toSchur.colT i t b) / (2 * S.D) *
        (part i.1 (S.toSchur.colT j t b) / (2 * S.D))) -
        (S.Gt i.1 i.2.1 i.2.2 t b : ℚ) * S.Gt i.1 j.2.1 j.2.2 t b| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ t ∈ Tp S, ∑ b, (2 * |(S.Gt i.1 i.2.1 i.2.2 t b : ℚ)| +
        2 * |(S.Gt i.1 j.2.1 j.2.2 t b : ℚ)| + 2 * S.cnt i.1 i.2.1 t) :=
        Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun b _ => term t ht b
    _ = 2 * ∑ t ∈ Tp S, ∑ b, |(S.Gt i.1 i.2.1 i.2.2 t b : ℚ)| +
        2 * ∑ t ∈ Tp S, ∑ b, |(S.Gt i.1 j.2.1 j.2.2 t b : ℚ)| +
        6 * ∑ t ∈ Tp S, (S.cnt i.1 i.2.1 t : ℚ) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Fin.sum_univ_three]
        ring
    _ ≤ _ := by linarith

/-! ### The strain from the hits -/

theorem joinF_key {α β : Type} (kx : α → Z3) (ky : β → Z3) :
    ∀ (n : ℕ) (xs : List α) (ys : List β) (m : α × β), m ∈ joinF kx ky n xs ys → kx m.1 = ky m.2
  | 0, _, _, m, h => by simp [joinF] at h
  | _ + 1, [], _, m, h => by simp [joinF] at h
  | _ + 1, _ :: _, [], m, h => by simp [joinF] at h
  | n + 1, x :: xs, y :: ys, m, h => by
    unfold joinF at h
    split_ifs at h with h1 h2
    · exact joinF_key kx ky n xs (y :: ys) m h
    · exact joinF_key kx ky n (x :: xs) ys m h
    · rcases List.mem_cons.mp h with rfl | h
      · exact eq_of_not_lt3 h1 h2
      · exact joinF_key kx ky n xs (y :: ys) m h

theorem flatMap_sum {α β : Type} {M : Type*} [AddCommMonoid M] (L : List α) (f : α → List β)
    (F : β → M) : (L.flatMap fun a => (f a).map F).sum = (L.map fun a => ((f a).map F).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, ih]

theorem sreps_sum {M : Type*} [AddCommMonoid M] (F : Z3 × ℕ × Bool → M) :
    (S.sreps.map F).sum = ((List.finRange S.k).map fun p =>
      F (S.reps.get p, p.1, true) + F (-S.reps.get p, p.1, false)).sum := by
  unfold sreps
  rw [((mergeAll_perm _ _ _).map F).sum_eq, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_flatMap, flatMap_sum]
  simp [add_comm, negT_eq]

theorem sreps_mem {y : Z3 × ℕ × Bool} (hy : y ∈ S.sreps) :
    ∃ p : Fin S.k, y = (S.reps.get p, p.1, true) ∨ y = (-S.reps.get p, p.1, false) := by
  unfold sreps at hy
  rw [(mergeAll_perm _ _ _).mem_iff, List.mem_flatten] at hy
  obtain ⟨l, hl, hy⟩ := hy
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp only [List.mem_singleton] at hy <;> subst hy
  · exact ⟨p, Or.inl rfl⟩
  · exact ⟨p, Or.inr rfl⟩

theorem rT_ne_neg {i : S.toSchur.Ix} (hr : S.toSchur.rT i ≠ 0) : S.toSchur.rT i ≠ -S.toSchur.rT i :=
  fun e => hr (by
    have h2 : (2 : ℤ) • S.toSchur.rT i = 0 := by
      rw [two_zsmul]; nth_rewrite 2 [e]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num))

theorem sterm_off (i j : S.toSchur.Ix) {x : Cand} (h1 : x.q ≠ S.toSchur.rT j)
    (h2 : x.q ≠ -S.toSchur.rT j) : S.sterm i j x = 0 := by
  simp [sterm, phaseT_off h1 h2, gdot]

theorem sum_filter_eq_ite {α : Type} (l : List α) (p : α → Bool) (f : α → ℚ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  rw [← sum_filter_of_zero l p (fun x => if p x then f x else 0) (fun x _ h => by simp [h])]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  rw [if_pos (List.mem_filter.mp hx).2]

theorem strainT_hits (adm : Admitted S.toSchur.rp)
    (hlow : ∀ r ∈ S.reps, S.toSchur.nsq r ≤ S.Flo) {σ : Sector} (sh : Shape S σ)
    (i j : S.toSchur.Ix) :
    S.toSchur.strainT i j = (((S.lowHits i.2.1).filter fun m => m.2.2.1 = j.2.1.1).map
      fun m => S.sterm i j m.1).sum := by
  have hrj : S.toSchur.rT j ≠ 0 := fun e =>
    adm.nonzero j.2.1 (by rw [SchurData.rp]; exact (Z3.mode_eq_zero).mpr e)
  have lowj : S.toSchur.nsq (S.toSchur.rT j) ≤ S.Flo := hlow _ (List.get_mem _ _)
  rw [strainT_streams, ← ((S.merged_perm i.2.1).map _).sum_eq]
  rw [← sum_filter_of_zero _ (fun x => !S.high x) _ (fun x hx hf => by
    simp only [Bool.not_eq_false'] at hf
    have hN := nsq_cand (mem_streams_of_merged hx)
    have hh := (ltZ_iff _ _).mp hf
    rw [hN] at hh
    refine sterm_off i j (fun e => ?_) (fun e => ?_)
    · rw [e] at hh; omega
    · rw [e, nsq_neg] at hh; omega)]
  change ((S.low i.2.1).map (S.sterm i j)).sum = _
  rw [sum_filter_eq_ite]
  unfold lowHits
  rw [joinF_sum (fun x : Cand => x.q) (fun y : Z3 × ℕ × Bool => y.1)
    (fun m => if decide (m.2.2.1 = j.2.1.1) = true then S.sterm i j m.1 else 0) _ _ _ le_rfl
    (sh.low i.2.1) sh.sreps]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rw [sreps_sum]
  simp only [decide_eq_true_eq]
  rw [← Fin.sum_univ_def]
  have e : ∀ p : Fin S.k, ((if x.q = S.reps.get p then
        (if p.1 = j.2.1.1 then S.sterm i j x else 0) else 0) +
      (if x.q = -S.reps.get p then (if p.1 = j.2.1.1 then S.sterm i j x else 0) else 0)) =
      if p = j.2.1 then ((if x.q = S.toSchur.rT j then S.sterm i j x else 0) +
        (if x.q = -S.toSchur.rT j then S.sterm i j x else 0)) else 0 := by
    intro p
    by_cases hp : p = j.2.1
    · subst hp; simp only [if_true]; rfl
    · have : p.1 ≠ j.2.1.1 := fun h => hp (Fin.ext h)
      simp [this, hp]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h1 : x.q = S.toSchur.rT j
  · rw [if_pos h1, if_neg (by rw [h1]; exact rT_ne_neg hrj), add_zero]
  · by_cases h2 : x.q = -S.toSchur.rT j
    · rw [if_neg h1, if_pos h2, zero_add]
    · rw [if_neg h1, if_neg h2, add_zero, sterm_off i j h1 h2]

theorem phaseT_self (σ : Sector) (r : Z3) : phaseT σ r r = σ.phase := by simp [phaseT]

theorem phaseT_negself (σ : Sector) {r : Z3} (h : r ≠ -r) : phaseT σ r (-r) = conjQ σ.phase := by
  unfold phaseT
  rw [if_neg (Ne.symm h), if_pos rfl]

theorem gam_eq (σ : Sector) {r r' : Z3} (hr : r ≠ -r) (hr' : r' ≠ -r') (s1 sgn : Bool) :
    gdot (phaseT σ r (if s1 then r else -r)) (phaseT σ r' (if sgn then r' else -r')) =
      gam σ s1 sgn := by
  cases σ <;> cases s1 <;> cases sgn <;>
    simp [phaseT_self, phaseT_negself _ hr, phaseT_negself _ hr', gdot, gam, sg, Sector.phase, conjQ,
      zneg_eq]

theorem mkP_b (σ : Sector) (p : Fin S.k) (a : Fin 2) : (S.mkP σ p).b a = S.ax p a := by
  fin_cases a <;> rfl

theorem srow_getD (p p' : Fin S.k) :
    (S.srow p).getD p'.1 [] = ((S.lowHits p).filter fun m => m.2.2.1 = p'.1).map
      fun m => (m.1, m.2.2.2) := by
  unfold srow
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  congr 1
  refine List.filter_congr fun m _ => ?_
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem strainB_eq (σ : Sector) (p p' : Fin S.k) (a a' : Fin 2) (up : Bool) :
    S.strainB σ (S.mkP σ p, a) (S.mkP σ p', a') up = (((S.lowHits p).filter fun m =>
      m.2.2.1 = p'.1).map fun m => (if up then ce else fl) (sc * (gam σ m.1.s1 m.2.2.2 *
        dot3 m.1.pr.row.n (S.ax p' a') * beta m.1.pr a)) m.1.pr.row.d4).sum := by
  have e1 : (S.mkP σ p).srow = S.srow p := rfl
  have e2 : (S.mkP σ p').p = p' := rfl
  simp only [strainB, e1, e2, mkP_b]
  rw [srow_getD, List.map_map]
  rfl

theorem strain_encl (adm : Admitted S.toSchur.rp) (hD : 0 < S.D)
    (hlow : ∀ r ∈ S.reps, S.toSchur.nsq r ≤ S.Flo) {σ : Sector} (sh : Shape S σ)
    (i j : S.toSchur.Ix) (hi : i.1 = σ) (hj : j.1 = σ) :
    (S.strainB σ (S.mkP σ i.2.1, i.2.2) (S.mkP σ j.2.1, j.2.2) false : ℚ) ≤
        (sc : ℚ) * S.toSchur.strainT i j / 2 ∧
      (sc : ℚ) * S.toSchur.strainT i j / 2 ≤
        (S.strainB σ (S.mkP σ i.2.1, i.2.2) (S.mkP σ j.2.1, j.2.2) true : ℚ) := by
  have hr : ∀ i : S.toSchur.Ix, S.toSchur.rT i ≠ 0 := fun i e =>
    adm.nonzero i.2.1 (by rw [SchurData.rp]; exact (Z3.mode_eq_zero).mpr e)
  rw [strainT_hits adm hlow sh i j, strainB_eq, strainB_eq, Int.cast_list_sum, Int.cast_list_sum,
    List.map_map, List.map_map, ← List.sum_map_mul_left, div_eq_mul_inv,
    ← List.sum_map_mul_right]
  have key : ∀ m ∈ (S.lowHits i.2.1).filter (fun m => m.2.2.1 = j.2.1.1),
      (sc : ℚ) * S.sterm i j m.1 * 2⁻¹ = ((sc * (gam σ m.1.s1 m.2.2.2 *
        dot3 m.1.pr.row.n (S.ax j.2.1 j.2.2) * beta m.1.pr i.2.2) : ℤ) : ℚ) / m.1.pr.row.d4 := by
    intro m hm
    obtain ⟨hmem, hidx⟩ := List.mem_filter.mp hm
    simp only [decide_eq_true_eq] at hidx
    have hk := joinF_key _ _ _ _ _ m hmem
    obtain ⟨hx, hy⟩ := joinF_mem _ _ _ _ _ m hmem
    have hxs := mem_streams_of_merged (List.mem_filter.mp hx).1
    obtain ⟨hδ, hd4⟩ := cand_δ hxs
    obtain ⟨p, hp⟩ := sreps_mem hy
    have hq : m.1.q = if m.2.2.2 then S.toSchur.rT j else -S.toSchur.rT j := by
      rcases hp with hp | hp <;> rw [hp] at hidx <;> simp only at hidx <;>
        have hpj : p = j.2.1 := Fin.ext hidx <;> subst hpj <;> rw [hk, hp] <;> rfl
    have hg : gdot (phaseT i.1 (S.toSchur.rT i) (if m.1.s1 then S.toSchur.rT i else
        -S.toSchur.rT i)) (phaseT j.1 (S.toSchur.rT j) m.1.q) = gam σ m.1.s1 m.2.2.2 := by
      rw [hq, hi, hj]
      exact gam_eq σ (rT_ne_neg (hr i)) (rT_ne_neg (hr j)) _ _
    rw [sterm, hg, hd4]
    have e : S.ax j.2.1 j.2.2 = S.toSchur.bT j := S.ax_eq j.1 _ _
    rw [e, sc]
    have hδ' : (m.1.pr.row.δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hD' : (S.D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    push_cast
    field_simp
    ring
  constructor
  · refine List.sum_le_sum fun m hm => ?_
    simp only [Function.comp_apply, Bool.false_eq_true, if_false]
    rw [key m hm]
    obtain ⟨hmem, -⟩ := List.mem_filter.mp hm
    obtain ⟨hx, -⟩ := joinF_mem _ _ _ _ _ m hmem
    obtain ⟨hδ, hd4⟩ := cand_δ (mem_streams_of_merged (List.mem_filter.mp hx).1)
    exact (fl_bound _ _ (by rw [hd4]; positivity)).1
  · refine List.sum_le_sum fun m hm => ?_
    simp only [Function.comp_apply, if_true]
    rw [key m hm]
    obtain ⟨hmem, -⟩ := List.mem_filter.mp hm
    obtain ⟨hx, -⟩ := joinF_mem _ _ _ _ _ m hmem
    obtain ⟨hδ, hd4⟩ := cand_δ (mem_streams_of_merged (List.mem_filter.mp hx).1)
    exact (ce_bound _ _ (by rw [hd4]; positivity)).1

/-! ### The witness, viscous and Gram entries -/

/-- The coordinate of an index in the pair records of its sector. -/
def emb (σ : Sector) (i : S.toSchur.Ix) : PInfo S × Fin 2 := (S.mkP σ i.2.1, i.2.2)

theorem cidx_emb (σ : Sector) (i : S.toSchur.Ix) : S.cidx (emb σ i) = S.toSchur.sidx i := rfl

theorem pow2_eq (e : ℤ) : pow2 e = (2 : ℚ) ^ e := by
  unfold pow2
  split_ifs with h
  · rw [← Int.toNat_of_nonneg h, zpow_natCast]; push_cast; rfl
  · have h' : ((-e).toNat : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    rw [show e = -((-e).toNat : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
    push_cast
    rw [one_div]
    congr 2
    omega

theorem sc_pos : 0 < sc := by
  unfold sc sc0
  positivity

theorem visc_eq (σ : Sector) (i : S.toSchur.Ix) :
    S.visc (emb σ i) = viscousQ S.ν S.D S.toSchur.cv S.toSchur.rp i i := by
  simp only [viscousQ, Matrix.of_apply, if_true, visc, emb, mkP_b]
  have hb : S.ax i.2.1 i.2.2 = S.toSchur.bT i := S.ax_eq i.1 _ _
  rw [hb, S.nsqT_toSchur, ← normSq_mode, bT_mode, ← nsq_mode]
  rfl

theorem gramD_eq (σ : Sector) (i : S.toSchur.Ix) :
    S.gramD (emb σ i) = gramQ S.toSchur.cv S.toSchur.rp i i := by
  simp only [gramQ, Matrix.of_apply, if_true, gramD, emb, mkP_b]
  have hb : S.ax i.2.1 i.2.2 = S.toSchur.bT i := S.ax_eq i.1 _ _
  rw [hb, ← normSq_mode, bT_mode]

/-! ### Interval arithmetic -/

theorem nonnegZ_iff (x : ℤ) : nonnegZ x = true ↔ 0 ≤ x := by
  have := ltZ_iff x 0
  unfold nonnegZ
  cases h : ltZ x 0 <;> simp_all

theorem mulLo_le (x : ℤ) (y : ℚ) : (mulLo x y : ℚ) ≤ x * y := by
  have := (fl_bound (x * y.num) y.den (by exact_mod_cast y.den_pos)).1
  rw [mulLo]
  calc _ ≤ _ := this
    _ = x * y := by push_cast; rw [mul_div_assoc, Rat.num_div_den]

theorem le_mulHi (x : ℤ) (y : ℚ) : (x : ℚ) * y ≤ mulHi x y := by
  have := (ce_bound (x * y.num) y.den (by exact_mod_cast y.den_pos)).1
  rw [mulHi]
  calc (x : ℚ) * y = ((x * y.num : ℤ) : ℚ) / ((y.den : ℤ) : ℚ) := by
        push_cast; rw [mul_div_assoc, Rat.num_div_den]
    _ ≤ _ := this

theorem ivLo_eq (x : ℤ) (lo hi : ℚ) :
    ivLo x lo hi = if nonnegZ x then mulLo x lo else mulLo x hi := by
  cases x <;> rfl

theorem ivHi_eq (x : ℤ) (lo hi : ℚ) :
    ivHi x lo hi = if nonnegZ x then mulHi x hi else mulHi x lo := by
  cases x <;> rfl

theorem ivLo_le {x : ℤ} {A : ℝ} (hx : (x : ℝ) ≤ A) {lo hi : ℚ} {t : ℝ} (h0 : 0 ≤ (lo : ℝ))
    (hl : (lo : ℝ) ≤ t) (hh : t ≤ hi) : (ivLo x lo hi : ℝ) ≤ A * t := by
  have ht : 0 ≤ t := h0.trans hl
  rw [ivLo_eq]
  split_ifs with h
  · have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast (nonnegZ_iff x).mp h
    have := mulLo_le x lo
    have c : ((mulLo x lo : ℤ) : ℝ) ≤ (x : ℝ) * lo := by exact_mod_cast this
    calc _ ≤ (x : ℝ) * lo := c
      _ ≤ x * t := mul_le_mul_of_nonneg_left hl hx0
      _ ≤ A * t := mul_le_mul_of_nonneg_right hx ht
  · have hx0 : (x : ℝ) < 0 := by
      exact_mod_cast lt_of_not_ge ((nonnegZ_iff x).not.mp h)
    have := mulLo_le x hi
    have c : ((mulLo x hi : ℤ) : ℝ) ≤ (x : ℝ) * hi := by exact_mod_cast this
    calc _ ≤ (x : ℝ) * hi := c
      _ ≤ x * t := mul_le_mul_of_nonpos_left hh hx0.le
      _ ≤ A * t := mul_le_mul_of_nonneg_right hx ht

theorem le_ivHi {x : ℤ} {A : ℝ} (hx : A ≤ (x : ℝ)) {lo hi : ℚ} {t : ℝ} (h0 : 0 ≤ (lo : ℝ))
    (hl : (lo : ℝ) ≤ t) (hh : t ≤ hi) : A * t ≤ (ivHi x lo hi : ℝ) := by
  have ht : 0 ≤ t := h0.trans hl
  rw [ivHi_eq]
  split_ifs with h
  · have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast (nonnegZ_iff x).mp h
    have := le_mulHi x hi
    have c : (x : ℝ) * hi ≤ ((mulHi x hi : ℤ) : ℝ) := by exact_mod_cast this
    calc A * t ≤ x * t := mul_le_mul_of_nonneg_right hx ht
      _ ≤ x * hi := mul_le_mul_of_nonneg_left hh hx0
      _ ≤ _ := c
  · have hx0 : (x : ℝ) < 0 := by
      exact_mod_cast lt_of_not_ge ((nonnegZ_iff x).not.mp h)
    have := le_mulHi x lo
    have c : (x : ℝ) * lo ≤ ((mulHi x lo : ℤ) : ℝ) := by exact_mod_cast this
    calc A * t ≤ x * t := mul_le_mul_of_nonneg_right hx ht
      _ ≤ x * lo := mul_le_mul_of_nonpos_left hl hx0.le
      _ ≤ _ := c

theorem kq_eq {σ : Sector} (hp : S.toSchur.packOk σ = true) (i j : S.toSchur.Ix) (hi : i.1 = σ)
    (hj : j.1 = σ) : S.toSchur.kq i j = 2 * (2 : ℚ) ^ (S.kex σ (emb σ i) (emb σ j)) *
      (cdotPk (S.toSchur.wit σ) (S.toSchur.offset σ) (S.wbase σ)
        (packs (S.toSchur.offset σ) (S.wbase σ) S.toSchur.dim (S.toSchur.wit σ))
        (S.toSchur.sidx i) (S.toSchur.sidx j) : ℚ) := by
  simp only [SchurData.packOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨len, rows⟩, -⟩ := hp
  have base : 2 * S.toSchur.dim * S.toSchur.offset σ * S.toSchur.offset σ < S.wbase σ :=
    Nat.lt_log2_self.trans_le (Nat.le_add_right _ _)
  subst hi
  rw [SchurData.kq, if_pos hj.symm, cdotPk_eq len (fun r hr => (rows r hr).1)
    (fun r hr => (rows r hr).2) base (S.toSchur.sidx_lt i) (S.toSchur.sidx_lt j)]
  simp only [SchurData.cq, kex, cidx_emb, pow2_eq, zpow_add₀ (two_ne_zero (α := ℚ)), Finset.mul_sum,
    Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem k_encl {σ : Sector} (hp : S.toSchur.packOk σ = true) (i j : S.toSchur.Ix) (hi : i.1 = σ)
    (hj : j.1 = σ) : (S.kLo σ (emb σ i) (emb σ j) : ℚ) ≤ sc * S.toSchur.kq i j ∧
      (sc : ℚ) * S.toSchur.kq i j ≤ S.kHi σ (emb σ i) (emb σ j) := by
  rw [kq_eq hp i j hi hj]
  have hk : ((S.kc σ (emb σ i) (emb σ j) : ℤ) : ℚ) = 2 * (cdotPk (S.toSchur.wit σ)
      (S.toSchur.offset σ) (S.wbase σ) (packs (S.toSchur.offset σ) (S.wbase σ) S.toSchur.dim
        (S.toSchur.wit σ)) (S.toSchur.sidx i) (S.toSchur.sidx j) : ℚ) * sc := by
    simp [kc, cidx_emb]
  set e := S.kex σ (emb σ i) (emb σ j)
  have val : (sc : ℚ) * (2 * (2 : ℚ) ^ e * (cdotPk (S.toSchur.wit σ) (S.toSchur.offset σ)
      (S.wbase σ) (packs (S.toSchur.offset σ) (S.wbase σ) S.toSchur.dim (S.toSchur.wit σ))
      (S.toSchur.sidx i) (S.toSchur.sidx j) : ℚ)) =
      (S.kc σ (emb σ i) (emb σ j) : ℚ) * (2 : ℚ) ^ e := by rw [hk]; ring
  rw [val]
  unfold kLo kHi
  split_ifs with h
  · have he : 0 ≤ e := (nonnegZ_iff _).mp h
    have : ((2 : ℚ) ^ e) = ((2 ^ e.toNat : ℕ) : ℚ) := by
      rw [← Int.toNat_of_nonneg he, zpow_natCast]; push_cast; rw [Int.toNat_of_nonneg he]
    rw [this]
    push_cast
    exact ⟨le_rfl, le_rfl⟩
  · have he : e < 0 := lt_of_not_ge ((nonnegZ_iff _).not.mp h)
    have hd : (0 : ℤ) < ((2 ^ (-e).toNat : ℕ) : ℤ) := by positivity
    have : (2 : ℚ) ^ e = 1 / (((2 ^ (-e).toNat : ℕ) : ℤ) : ℚ) := by
      have h2 : e = -(((-e).toNat : ℕ) : ℤ) := by omega
      calc (2 : ℚ) ^ e = (2 : ℚ) ^ (-(((-e).toNat : ℕ) : ℤ)) := by rw [← h2]
        _ = _ := by rw [_root_.zpow_neg, zpow_natCast]; push_cast; rw [one_div]
    rw [this, mul_one_div]
    exact ⟨(fl_bound _ _ hd).1, (ce_bound _ _ hd).1⟩

/-! ### Entries -/

theorem mkP_acc (σ : Sector) (p : Fin S.k) (a : Fin 2) :
    (S.mkP σ p).accP a = S.accP σ p a ∧ (S.mkP σ p).accN a = S.accN σ p a ∧
      (S.mkP σ p).msum a = S.msum σ p a ∧ (S.mkP σ p).rho a = S.rho σ p a := by
  fin_cases a <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem same_emb (σ : Sector) (i j : S.toSchur.Ix) (hi : i.1 = σ) (hj : j.1 = σ) :
    S.same (emb σ i) (emb σ j) = true ↔ i = j := by
  rw [same, Nat.beq_eq, cidx_emb, cidx_emb]
  constructor
  · intro h
    obtain ⟨σi, pi, ai⟩ := i
    obtain ⟨σj, pj, aj⟩ := j
    simp only [SchurData.sidx] at h hi hj
    subst hi hj
    have : pi.1 = pj.1 := by have := ai.2; have := aj.2; omega
    have h2 : ai.1 = aj.1 := by omega
    rw [Fin.ext this, Fin.ext h2]
  · rintro rfl; rfl

theorem gr_bound (hs : scalarsOk S.toSchur = true) (adm : Admitted S.toSchur.rp) {σ : Sector}
    (sh : Shape S σ) (i j : S.toSchur.Ix) (hi : i.1 = σ) (hj : j.1 = σ) :
    ((S.gr σ (emb σ i) (emb σ j) - S.err (emb σ i) (emb σ j) : ℤ) : ℚ) ≤
        ((sc0 : ℚ) * sc0) * projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp
          (Tset S) i j ∧
      ((sc0 : ℚ) * sc0) * projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp
          (Tset S) i j ≤ ((S.gr σ (emb σ i) (emb σ j) + S.err (emb σ i) (emb σ j) : ℤ) : ℚ) := by
  have h := cross_encl hs adm sh i j hi hj
  have hg : S.gr σ (emb σ i) (emb σ j) = 2 * ∑ t ∈ Tp S, ∑ b, S.Gt σ i.2.1 i.2.2 t b *
      S.Gt σ j.2.1 j.2.2 t b := by
    rw [gr, emb, emb, (mkP_acc σ i.2.1 i.2.2).1, (mkP_acc σ i.2.1 i.2.2).2.1,
      (mkP_acc σ i.2.1 i.2.2).2.2.1]
    rw [show S.cidx (S.mkP σ j.2.1, j.2.2) = 2 * j.2.1.1 + j.2.2.1 from rfl, gram_eq sh]
  have he : S.err (emb σ i) (emb σ j) = 2 * (2 * S.rho σ i.2.1 i.2.2 + 2 * S.rho σ j.2.1 j.2.2 +
      6 * S.hcount σ i.2.1) := by
    rw [err, emb, emb, (mkP_acc σ i.2.1 i.2.2).2.2.2, (mkP_acc σ j.2.1 j.2.2).2.2.2]
    rfl
  rw [hg, he]
  push_cast at h ⊢
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

variable (S) in
/-- The Schur matrix of `coercive_of_sineRows_leray` on the high columns `Tset`. -/
noncomputable def schurS : Matrix S.toSchur.Ix S.toSchur.Ix ℝ :=
  Real.pi ^ 2 • ((viscousQ S.ν S.D S.toSchur.cv S.toSchur.rp).map (fun q : ℚ => (q : ℝ)) -
      ((S.d : ℝ) - S.α)⁻¹ • (projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp
        (Tset S)).map (fun q : ℚ => (q : ℝ))) +
    Real.pi • (strainQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp).map
      (fun q : ℚ => (q : ℝ)) -
    (S.α : ℝ) • (gramQ S.toSchur.cv S.toSchur.rp).map (fun q : ℚ => (q : ℝ))

theorem schurS_apply (i j : S.toSchur.Ix) :
    S.schurS i j = ((viscousQ S.ν S.D S.toSchur.cv S.toSchur.rp i j - S.gap *
        projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp (Tset S) i j : ℚ) : ℝ) *
        Real.pi ^ 2 +
      ((strainQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp i j : ℚ) : ℝ) * Real.pi +
      ((-(S.α * gramQ S.toSchur.cv S.toSchur.rp i j) : ℚ) : ℝ) := by
  simp only [schurS, gap, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]
  push_cast
  ring

theorem a_encl (hs : scalarsOk S.toSchur = true) (adm : Admitted S.toSchur.rp) {σ : Sector}
    (sh : Shape S σ) (i j : S.toSchur.Ix) (hi : i.1 = σ) (hj : j.1 = σ) :
    (S.aLo σ (emb σ i) (emb σ j) : ℚ) ≤ (sc : ℚ) *
        (viscousQ S.ν S.D S.toSchur.cv S.toSchur.rp i j - S.gap *
          projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp (Tset S) i j) ∧
      (sc : ℚ) * (viscousQ S.ν S.D S.toSchur.cv S.toSchur.rp i j - S.gap *
          projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp (Tset S) i j) ≤
        (S.aHi σ (emb σ i) (emb σ j) : ℚ) := by
  obtain ⟨-, -, -, -, -, -, -, -, hgap, -⟩ := scalars_of hs
  have hg : 0 ≤ S.gap := by rw [gap]; exact inv_nonneg.mpr (by linarith)
  obtain ⟨g1, g2⟩ := gr_bound hs adm sh i j hi hj
  set P := projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp (Tset S) i j
  set G := S.gr σ (emb σ i) (emb σ j)
  set E := S.err (emb σ i) (emb σ j)
  have key : (sc : ℚ) * (S.gap * P) = S.gap * (((sc0 : ℚ) * sc0) * P) := by
    simp only [sc, Int.cast_mul]; ring
  have lo : (mulHi (G + E) S.gap : ℚ) ≥ (sc : ℚ) * (S.gap * P) := by
    rw [key]
    refine le_trans ?_ (le_mulHi _ _)
    push_cast
    rw [mul_comm ((G : ℚ) + E)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast g2) hg
  have hi' : (mulLo (G - E) S.gap : ℚ) ≤ (sc : ℚ) * (S.gap * P) := by
    rw [key]
    refine le_trans (mulLo_le _ _) ?_
    push_cast
    rw [mul_comm ((G : ℚ) - E)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast g1) hg
  have hv : ∀ up : Bool, ((if S.same (emb σ i) (emb σ j) then (if up then mulHi else mulLo)
      sc (S.visc (emb σ i)) else 0 : ℤ) : ℚ) =
      (if i = j then ((if up then mulHi else mulLo) sc (S.visc (emb σ i)) : ℚ) else 0) := by
    intro up
    by_cases h : i = j
    · rw [if_pos ((same_emb σ i j hi hj).mpr h), if_pos h]
    · rw [if_neg (fun e => h ((same_emb σ i j hi hj).mp e)), if_neg h]; rfl
  have hV : viscousQ S.ν S.D S.toSchur.cv S.toSchur.rp i j =
      if i = j then S.visc (emb σ i) else 0 := by
    by_cases h : i = j
    · subst h; rw [if_pos rfl, visc_eq]
    · simp only [viscousQ, Matrix.of_apply, if_neg h]
  have v1 := mulLo_le sc (S.visc (emb σ i))
  have v2 := le_mulHi sc (S.visc (emb σ i))
  constructor
  · have := hv false
    simp only [Bool.false_eq_true, if_false] at this
    rw [aLo, Int.cast_sub, this, hV, mul_sub]
    split_ifs
    · linarith
    · linarith
  · have := hv true
    simp only [if_true] at this
    rw [aHi, Int.cast_sub, this, hV, mul_sub]
    split_ifs
    · linarith
    · linarith

theorem b_encl (hs : scalarsOk S.toSchur = true) (adm : Admitted S.toSchur.rp)
    (hlow : ∀ r ∈ S.reps, S.toSchur.nsq r ≤ S.Flo) {σ : Sector} (sh : Shape S σ)
    (i j : S.toSchur.Ix) (hi : i.1 = σ) (hj : j.1 = σ) :
    (S.bB σ (emb σ i) (emb σ j) false : ℚ) ≤
        (sc : ℚ) * strainQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp i j ∧
      (sc : ℚ) * strainQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp i j ≤
        (S.bB σ (emb σ i) (emb σ j) true : ℚ) := by
  have hD := (scalars_of hs).1
  have h1 := strain_encl adm hD hlow sh i j hi hj
  have h2 := strain_encl adm hD hlow sh j i hj hi
  have e : strainQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp i j =
      (S.toSchur.strainT i j + S.toSchur.strainT j i) / 2 := by
    simp only [strainQ, Matrix.of_apply]
    rw [S.toSchur.strainS_eq adm, S.toSchur.strainS_eq adm]
  rw [e]
  simp only [bB, emb, Int.cast_add]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem e_encl {σ : Sector} (i j : S.toSchur.Ix)
    (hi : i.1 = σ) (hj : j.1 = σ) :
    (S.eLo (emb σ i) (emb σ j) : ℚ) ≤ (sc : ℚ) * -(S.α * gramQ S.toSchur.cv S.toSchur.rp i j) ∧
      (sc : ℚ) * -(S.α * gramQ S.toSchur.cv S.toSchur.rp i j) ≤
        (S.eHi (emb σ i) (emb σ j) : ℚ) := by
  have v1 := mulLo_le sc (S.α * S.gramD (emb σ i))
  have v2 := le_mulHi sc (S.α * S.gramD (emb σ i))
  by_cases h : i = j
  · subst h
    rw [eLo, eHi, if_pos ((same_emb σ i i hi hj).mpr rfl), if_pos ((same_emb σ i i hi hj).mpr rfl),
      ← gramD_eq σ i]
    push_cast
    constructor <;> linarith
  · have hn : S.same (emb σ i) (emb σ j) = false := by
      cases e : S.same (emb σ i) (emb σ j)
      · rfl
      · exact absurd ((same_emb σ i j hi hj).mp e) h
    rw [eLo, eHi, hn]
    simp [gramQ, Matrix.of_apply, h]

theorem entry_encl (hs : scalarsOk S.toSchur = true) (adm : Admitted S.toSchur.rp)
    (hlow : ∀ r ∈ S.reps, S.toSchur.nsq r ≤ S.Flo) {σ : Sector} (sh : Shape S σ)
    (i j : S.toSchur.Ix) (hi : i.1 = σ) (hj : j.1 = σ) :
    (S.mLo σ (emb σ i) (emb σ j) : ℝ) ≤ (sc : ℝ) * S.schurS i j ∧
      (sc : ℝ) * S.schurS i j ≤ (S.mHi σ (emb σ i) (emb σ j) : ℝ) := by
  obtain ⟨a1, a2⟩ := a_encl hs adm sh i j hi hj
  obtain ⟨b1, b2⟩ := b_encl hs adm hlow sh i j hi hj
  obtain ⟨e1, e2⟩ := e_encl i j hi hj
  have p0 : (0 : ℝ) ≤ piLo := piLo_nonneg
  have p1 := piLo_lt.le
  have p2 := lt_piHi.le
  have q0 : (0 : ℝ) ≤ ((piLo ^ 2 : ℚ) : ℝ) := by push_cast; positivity
  have q1 : ((piLo ^ 2 : ℚ) : ℝ) ≤ Real.pi ^ 2 := by push_cast; exact pow_le_pow_left₀ p0 p1 2
  have q2 : Real.pi ^ 2 ≤ ((piHi ^ 2 : ℚ) : ℝ) := by
    push_cast; exact pow_le_pow_left₀ Real.pi_pos.le p2 2
  rw [schurS_apply]
  have cast : ∀ {x : ℤ} {y : ℚ}, (x : ℚ) ≤ y → (x : ℝ) ≤ (y : ℝ) := fun h => by exact_mod_cast h
  have cast' : ∀ {x : ℤ} {y : ℚ}, y ≤ (x : ℚ) → (y : ℝ) ≤ (x : ℝ) := fun h => by exact_mod_cast h
  constructor
  · rw [mLo, Int.cast_add, Int.cast_add]
    have t1 := ivLo_le (cast a1) q0 q1 q2
    have t2 := ivLo_le (cast b1) p0 p1 p2
    have t3 := cast e1
    push_cast at t1 t2 t3 ⊢
    nlinarith [t1, t2, t3]
  · rw [mHi, Int.cast_add, Int.cast_add]
    have t1 := le_ivHi (cast' a2) q0 q1 q2
    have t2 := le_ivHi (cast' b2) p0 p1 p2
    have t3 := cast' e2
    push_cast at t1 t2 t3 ⊢
    nlinarith [t1, t2, t3]

/-! ### Soundness -/

theorem proj_sum (i j : S.toSchur.Ix) :
    projCrossQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp (Tset S) i j =
      1 / (4 * (S.D : ℚ) ^ 2) * ∑ t ∈ Tz S, S.toSchur.gT i j t := by
  simp only [projCrossQ, Matrix.of_apply, Tset]
  rw [Finset.sum_image (fun a _ b _ e => Z3.mode_injective e)]
  simp only [colT_eq]
  rfl

theorem schurS_cross (adm : Admitted S.toSchur.rp) {i j : S.toSchur.Ix} (h : i.1 ≠ j.1) :
    S.schurS i j = 0 := by
  have ne : i ≠ j := fun e => h (by rw [e])
  rw [schurS_apply, proj_sum]
  simp only [S.toSchur.gT_cross h, Finset.sum_const_zero, mul_zero, sub_zero, viscousQ, gramQ,
    strainQ, Matrix.of_apply, if_neg ne, S.toSchur.strainS_eq adm, S.toSchur.strainT_cross h,
    S.toSchur.strainT_cross (Ne.symm h)]
  simp

theorem schurS_symm : S.schurSᵀ = S.schurS := by
  ext i j
  rw [Matrix.transpose_apply, schurS_apply, schurS_apply, proj_sum, proj_sum]
  have v : viscousQ S.ν S.D S.toSchur.cv S.toSchur.rp j i =
      viscousQ S.ν S.D S.toSchur.cv S.toSchur.rp i j := by
    by_cases h : i = j
    · rw [h]
    · simp only [viscousQ, Matrix.of_apply]; rw [if_neg (Ne.symm h), if_neg h]
  have g : gramQ S.toSchur.cv S.toSchur.rp j i = gramQ S.toSchur.cv S.toSchur.rp i j := by
    by_cases h : i = j
    · rw [h]
    · simp only [gramQ, Matrix.of_apply]; rw [if_neg (Ne.symm h), if_neg h]
  have st : strainQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp j i =
      strainQ S.D S.toSchur.cv S.toSchur.l S.toSchur.v S.toSchur.rp i j := by
    simp only [strainQ, Matrix.of_apply]; ring
  have gt : ∀ t, S.toSchur.gT j i t = S.toSchur.gT i j t := fun t => by
    simp only [SchurData.gT]; exact Finset.sum_congr rfl fun a _ => gdot_comm _ _
  simp only [v, g, st, gt]

theorem coords_eq (σ : Sector) : S.coords σ = (S.toSchur.idx σ).map (emb σ) := by
  simp only [coords, pinfos, SchurData.idx, List.flatMap_map, List.map_flatMap]
  rfl

theorem schurS_posSemidef (hs : scalarsOk S.toSchur = true) (adm : Admitted S.toSchur.rp)
    (hlow : ∀ r ∈ S.reps, S.toSchur.nsq r ≤ S.Flo)
    (hsec : ∀ σ, S.toSchur.packOk σ = true ∧ Shape S σ ∧ ∀ i ∈ S.coords σ, S.rowOk σ i = true) :
    S.schurS.PosSemidef := by
  have he : (0 : ℝ) < sc := by exact_mod_cast sc_pos
  set K := (Matrix.of S.toSchur.kq).map (fun q : ℚ => (q : ℝ))
  have kb : ∀ i j : S.toSchur.Ix, i.1 = j.1 →
      ((S.kLo i.1 (emb i.1 i) (emb i.1 j) : ℝ) ≤ sc * K i j ∧
        (sc : ℝ) * K i j ≤ S.kHi i.1 (emb i.1 i) (emb i.1 j)) := by
    intro i j h
    obtain ⟨k1, k2⟩ := k_encl (hsec i.1).1 i j rfl h.symm
    simp only [K, Matrix.map_apply, Matrix.of_apply]
    constructor <;> [exact_mod_cast k1; exact_mod_cast k2]
  refine posSemidef_of_bounds (Mlo := Matrix.of fun i j => if i.1 = j.1 then
      ((S.mLo i.1 (emb i.1 i) (emb i.1 j) - S.kHi i.1 (emb i.1 i) (emb i.1 j) : ℤ) : ℝ) / sc +
        K i j else 0)
    (Mhi := Matrix.of fun i j => if i.1 = j.1 then
      ((S.mHi i.1 (emb i.1 i) (emb i.1 j) - S.kLo i.1 (emb i.1 i) (emb i.1 j) : ℤ) : ℝ) / sc +
        K i j else 0)
    S.toSchur.kq_posSemidef schurS_symm ?_ ?_ ?_
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs with h
    · have m := (entry_encl hs adm hlow (hsec i.1).2.1 i j rfl h.symm).1
      have k := (kb i j h).2
      have e : ((S.mLo i.1 (emb i.1 i) (emb i.1 j) - S.kHi i.1 (emb i.1 i) (emb i.1 j) : ℤ) : ℝ) /
          sc + K i j = ((S.mLo i.1 (emb i.1 i) (emb i.1 j) : ℝ) -
            S.kHi i.1 (emb i.1 i) (emb i.1 j) + sc * K i j) / sc := by
        field_simp; push_cast; ring
      rw [e, div_le_iff₀ he]
      linarith
    · rw [schurS_cross adm h]
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs with h
    · have m := (entry_encl hs adm hlow (hsec i.1).2.1 i j rfl h.symm).2
      have k := (kb i j h).1
      have e : ((S.mHi i.1 (emb i.1 i) (emb i.1 j) - S.kLo i.1 (emb i.1 i) (emb i.1 j) : ℤ) : ℝ) /
          sc + K i j = ((S.mHi i.1 (emb i.1 i) (emb i.1 j) : ℝ) -
            S.kLo i.1 (emb i.1 i) (emb i.1 j) + sc * K i j) / sc := by
        field_simp; push_cast; ring
      rw [e, le_div_iff₀ he]
      linarith
    · rw [schurS_cross adm h]
  · intro i
    obtain ⟨-, -, hrow⟩ := hsec i.1
    have row := hrow (emb i.1 i) (by rw [coords_eq]; exact List.mem_map_of_mem (self_mem_idx i))
    simp only [rowOk, decide_eq_true_eq, nmax_abs] at row
    rw [coords_eq, List.map_map] at row
    rw [sum_idx, Finset.sum_eq_single i.1]
    · have term : ∀ j ∈ S.toSchur.idx i.1, (if j = i then (0 : ℝ) else
          max |(Matrix.of fun i j => if i.1 = j.1 then
            ((S.mLo i.1 (emb i.1 i) (emb i.1 j) - S.kHi i.1 (emb i.1 i) (emb i.1 j) : ℤ) : ℝ) /
              sc + K i j else 0) i j - K i j|
          |(Matrix.of fun i j => if i.1 = j.1 then
            ((S.mHi i.1 (emb i.1 i) (emb i.1 j) - S.kLo i.1 (emb i.1 i) (emb i.1 j) : ℤ) : ℝ) /
              sc + K i j else 0) i j - K i j|) =
          (((if S.same (emb i.1 j) (emb i.1 i) then 0 else
            max |S.mLo i.1 (emb i.1 i) (emb i.1 j) - S.kHi i.1 (emb i.1 i) (emb i.1 j)|
              |S.mHi i.1 (emb i.1 i) (emb i.1 j) - S.kLo i.1 (emb i.1 i) (emb i.1 j)| : ℤ) : ℝ) /
            sc) := by
        intro j hj
        have hj1 : j.1 = i.1 := mem_idx hj
        have hsame : S.same (emb i.1 j) (emb i.1 i) = true ↔ j = i := same_emb i.1 j i hj1 rfl
        simp only [Matrix.of_apply, if_pos hj1.symm, add_sub_cancel_right]
        by_cases h : j = i
        · rw [if_pos h, if_pos (hsame.mpr h)]; simp
        · rw [if_neg h, if_neg (fun e => h (hsame.mp e))]
          push_cast
          rw [abs_div, abs_div, abs_of_pos he, max_div_div_right he.le]
      rw [List.map_congr_left term]
      have row' := (Int.cast_le (R := ℝ)).mpr row
      rw [Int.cast_list_sum, List.map_map] at row'
      simp only [Matrix.of_apply, if_true]
      rw [show ((Matrix.of S.toSchur.kq).map (fun q : ℚ => (q : ℝ))) i i = K i i from rfl,
        add_sub_cancel_right]
      simp only [div_eq_mul_inv]
      rw [List.sum_map_mul_right]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr he.le)
      exact row'
    · intro σ _ hσ
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      have hj1 : i.1 ≠ j.1 := by rw [mem_idx hj]; exact Ne.symm hσ
      have ne : j ≠ i := fun e => hj1 (by rw [e])
      simp [ne, hj1, K, SchurData.kq]
    · simp

end SparseData

open SparseData in
/-- A passing sparse replay is coercivity of the energy form at the sine rows of the data. -/
theorem verifySparse_sound (S : SparseData) (h : verifySparse S = true) :
    Coercive (S.ν : ℝ) fixtureLengths fixtureLattice (sineRows S.toSchur.l S.toSchur.v) (S.α : ℝ) := by
  simp only [verifySparse, SparseData.gatesOk, SparseData.sectorOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hreps⟩, hrows⟩, hroots⟩, hcomp⟩, hlow⟩, hgap⟩, ⟨hp1, hsh1⟩, hr1⟩ := h.1
  obtain ⟨⟨hp2, hsh2⟩, hr2⟩ := h.2
  obtain ⟨-, -, -, -, hvisc, hN, -, htail, hgap', -⟩ := scalars_of hs
  have adm := admitted_of hreps
  have hlow' : ∀ r ∈ S.reps, S.toSchur.nsq r ≤ S.Flo := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hlow
  have hsec : ∀ σ, S.toSchur.packOk σ = true ∧ Shape S σ ∧
      ∀ i ∈ S.coords σ, S.rowOk σ i = true := by
    intro σ
    cases σ
    · exact ⟨hp1, shape_of hsh1, List.all_eq_true.mp hr1⟩
    · exact ⟨hp2, shape_of hsh2, List.all_eq_true.mp hr2⟩
  have psd := schurS_posSemidef hs adm hlow' hsec
  exact coercive_of_sineRows_leray (scaled_of hs) hvisc (by exact_mod_cast hN)
    (divergence_of hrows) (bound_of hs hrows hroots) (by exact_mod_cast htail)
    (by exact_mod_cast hgap') adm (complete_of hs hcomp) (columns_eq hs hgap) psd



/-! ### The native checker equals the kernel one -/

theorem joinF_map {α β γ : Type} (kx : α → Z3) (ky : β → Z3) (ky' : γ → Z3) (f : β → γ)
    (hf : ∀ y, ky' (f y) = ky y) : ∀ (n : ℕ) (xs : List α) (ys : List β),
    joinF kx ky' n xs (ys.map f) = (joinF kx ky n xs ys).map fun m => (m.1, f m.2)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => rfl
  | n + 1, x :: xs, y :: ys => by
    simp only [List.map_cons, joinF, hf]
    split_ifs
    · exact joinF_map kx ky ky' f hf n xs (y :: ys)
    · exact joinF_map kx ky ky' f hf n (x :: xs) ys
    · rw [List.map_cons, ← joinF_map kx ky ky' f hf n xs (y :: ys)]; rfl

namespace SparseData

variable (S : SparseData)

theorem pairsW_map {β : Type} (σ : Sector) (f : Fin S.k × List Cand × List Grp → β) :
    (S.pairsW σ S.rowsD).map f = (List.finRange S.k).map fun p => f (p, S.merged p, S.groups σ p) := by
  unfold pairsW
  rw [List.map_map]
  rfl

theorem pairsW_all (σ : Sector) (f : Fin S.k × List Cand × List Grp → Bool) :
    (S.pairsW σ S.rowsD).all f = (List.finRange S.k).all fun p => f (p, S.merged p, S.groups σ p) := by
  unfold pairsW
  rw [List.all_map]
  rfl

theorem globalW_eq (σ : Sector) : S.globalW (S.pairsW σ S.rowsD) = S.global σ := by
  unfold globalW global
  rw [pairsW_map]

theorem colsW_eq (σ : Sector) : colsW (S.global σ) = S.cols σ := by
  unfold cols
  split <;> (rename_i h; rw [h]; rfl)

theorem gmaxW_eq (σ : Sector) : gmaxW (S.global σ) = S.gmax σ := rfl

theorem rhoMaxW_eq (σ : Sector) : S.rhoMaxW (S.pairsW σ S.rowsD) = S.rhoMax σ := by
  unfold rhoMaxW rhoMax
  rw [pairsW_map]
  rfl

theorem X_eq (σ : Sector) : 2 ^ (Nat.log2 (2 * S.rhoMax σ * S.gmax σ) + 1) + qmix = S.X σ :=
  rfl

theorem packedW_hits (σ : Sector) (p : Fin S.k) :
    hitsW (S.groups σ p) (packedW (S.X σ) (S.oallW (S.X σ) (S.gmax σ)) (S.cols σ)) =
      (S.hitsJ σ p).map fun m => (m.1, m.2, S.pack σ m.2 0, S.pack σ m.2 1, S.pack σ m.2 2) := by
  unfold hitsW packedW hitsJ
  rw [List.length_map]
  exact joinF_map _ _ _ _ (fun _ => rfl) _ _ _

theorem mkPW_eq (σ : Sector) (p : Fin S.k) :
    S.mkPW (packedW (S.X σ) (S.oallW (S.X σ) (S.gmax σ)) (S.cols σ)) S.sreps
      (p, S.merged p, S.groups σ p) = S.mkP σ p := by
  unfold mkPW mkP
  simp only [packedW_hits, accPW, accNW, msumW, List.map_map]
  rfl

theorem coordsW_eq (σ : Sector) :
    ((S.pairsW σ S.rowsD).map (S.mkPW (packedW (S.X σ) (S.oallW (S.X σ) (S.gmax σ)) (S.cols σ))
      S.sreps)).flatMap (fun P => [(P, 0), (P, 1)]) = S.coords σ := by
  rw [pairsW_map]
  simp only [mkPW_eq]
  rfl

theorem shapeW_eq (σ : Sector) : S.shapeW (S.pairsW σ S.rowsD) (S.cols σ) S.sreps = S.shapeOk σ := by
  unfold shapeW shapeOk
  rw [pairsW_all]
  rfl

theorem rowOkW_eq (σ : Sector) :
    S.rowOkW σ (S.X σ) (S.gmax σ) S.gap (S.toSchur.wit σ) (S.toSchur.offset σ)
      (S.wbase σ) (packs (S.toSchur.offset σ) (S.wbase σ) S.toSchur.dim (S.toSchur.wit σ))
      (S.coords σ) = S.rowOk σ :=
  rfl

theorem wbase_eq (σ : Sector) :
    2 ^ (Nat.log2 (2 * S.toSchur.dim * S.toSchur.offset σ * S.toSchur.offset σ) + 1) + qmix =
      S.wbase σ :=
  rfl

/-- The native sector check is the kernel one. -/
theorem sectorOk_eq_fast (σ : Sector) : S.sectorOk σ = S.sectorOkFast σ := by
  simp only [sectorOkFast, globalW_eq, colsW_eq, gmaxW_eq, rhoMaxW_eq, X_eq, coordsW_eq, shapeW_eq,
    wbase_eq, rowOkW_eq]
  rfl

end SparseData

theorem pos3_decide (t : Z3) : decide (Positive t.mode) = pos3 t := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, pos3_iff]

theorem repT_eq (t : Z3) : repT t = repTz t := by
  unfold repT repTz
  by_cases h : Positive t.mode
  · rw [if_pos h, if_pos ((pos3_iff t).mpr h)]
  · rw [if_neg h, if_neg (fun e => h ((pos3_iff t).mp e))]; rfl

namespace SparseData

variable (S : SparseData)

theorem scalarsOk_eq : scalarsOk S.toSchur = S.scalarsOkF :=
  decide_eq_decide.mpr Iff.rfl

theorem repsOk_eq : repsOk S.toSchur = S.repsOkF := by
  unfold repsOk repsOkF
  congr 1
  congr 1
  funext t
  rw [Bool.decide_and, pos3_decide]
  rfl

theorem rowsOk_eq : rowsOk S.toSchur = S.rowsOkF := by
  unfold rowsOk rowsOkF
  congr 1

theorem rootsOk_eq : rootsOk S.toSchur = S.rootsOkF := by
  unfold rootsOk rootsOkF
  congr 1

theorem completeOk_eq : completeOk S.toSchur = S.completeOkF := by
  unfold completeOk completeOkF
  congr 1
  congr 1; funext x; congr 1; funext y; congr 1; funext z
  rw [repT_eq]
  rfl

/-- The native gates are the kernel ones. -/
theorem gatesOk_eq_fast : S.gatesOk = S.gatesOkFast := by
  rw [gatesOk, gatesOkFast, scalarsOk_eq, repsOk_eq, rowsOk_eq, rootsOk_eq, completeOk_eq]
  rfl

end SparseData

/-- The native verdict is the kernel one. -/
theorem verifySparse_eq_fast (S : SparseData) :
    verifySparse S = (S.gatesOkFast && S.sectorOkFast .cosine && S.sectorOkFast .sine) := by
  rw [verifySparse, S.gatesOk_eq_fast, S.sectorOk_eq_fast, S.sectorOk_eq_fast]

/-! ### A tiny instance

No centre rows, cutoff `4`: the single low pair `(1, 1, 1)` and a diagonal Schur matrix, as `tiny`
of `SchurReplay`. The zero witness passes; a witness entry of `1000` overshoots. -/

/-- The tiny instance with a given first witness entry. -/
def tiny (c : ℤ) : SparseData where
  D := 15
  c := (15, 10, 6)
  ν := 1 / 20
  α := 1 / 2
  Hs := 0
  d := 4 / 5
  N := 4
  Fhi := 364
  Flo := 364
  box := (1, 1, 3)
  rows := []
  roots := []
  reps := [(1, 1, 1)]
  cosine := [(0, [c]), (0, [0, 0])]
  sine := [(0, [0]), (0, [0, 0])]

example : verifySparse (tiny 0) = true := by decide +kernel

example : verifySparse (tiny 1000) = false := by decide +kernel

end Navier.Stokes3Analytic.SchurSparse

/-- info: 'Navier.Stokes3Analytic.SchurSparse.verifySparse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.verifySparse_sound

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.sectorOk_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.sectorOk_eq_fast

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.gatesOk_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.gatesOk_eq_fast

/-- info: 'Navier.Stokes3Analytic.SchurSparse.verifySparse_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.verifySparse_eq_fast

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.schurS_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.schurS_posSemidef

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.entry_encl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.entry_encl

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.cross_encl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.cross_encl

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.gram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.gram_eq

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.strain_encl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.strain_encl

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.columns_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.columns_eq

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.proj_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.proj_split

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.part_colT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.part_colT

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.crossT_streams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.crossT_streams

/-- info: 'Navier.Stokes3Analytic.SchurSparse.SparseData.strainT_streams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.SparseData.strainT_streams

/-- info: 'Navier.Stokes3Analytic.SchurSparse.joinF_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.joinF_sum

/-- info: 'Navier.Stokes3Analytic.SchurSparse.mergeAll_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurSparse.mergeAll_perm
