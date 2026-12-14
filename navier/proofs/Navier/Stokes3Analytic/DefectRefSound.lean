import Navier.Stokes3Analytic.DefectSpec
import Navier.Stokes3Analytic.DefectRef
import Navier.Stokes3Analytic.SchurReplay

/-! Soundness of the reference defect checker: `checkCellRef_sound : B.checkCellRef c = true →
B.DefectSpec c`, for every record.

The list sums of `DefectRef.lean` are the `Finset` sums of `DefectSpec.lean` (`sum_map_range`,
`zL_eq`, `slots_row`): the admitted pairs are a `flatMap` of filters, and a filtered sum is the sum
of an `ite`. The outputs `nub outList` are the elements of `Out` without repetition
(`nubAux_spec`), so the sum over them is the `Finset` sum (`sum_Out`). Each real coefficient is
`sigma/C(12, j)` times the slot `α + β pi + γ pi^2` (`rcoef_eq`); the slot is within the first-order
enclosure at the pinned `pi` (`pi_encl`), which is at most `U/2^32` (`slotBound_le`). Summing,
`2 |T| sum rcoef^2 <= 2 |T| sigma^2 sum U^2/(C(12, j)^2 2^64) <= eps_c^2`, the checked inequality. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset SchurReplay

/-! ### Lists and finsets -/

theorem sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem sumR_eq (n : ℕ) (f : ℕ → ℤ) : sumR n f = ∑ i ∈ range n, f i := sum_map_range n f

theorem sum_filter_map {α : Type*} (xs : List α) (P : α → Bool) (f : α → ℤ) :
    ((xs.filter P).map f).sum = (xs.map fun x => if P x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : P x <;> simp [h, ih]

theorem sum_flatMap_map {α β : Type*} (xs : List α) (F : α → List β) (f : β → ℤ) :
    ((xs.flatMap F).map f).sum = (xs.map fun x => ((F x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem nubAux_spec (xs : List Z3) : ∀ acc : List Z3, acc.Nodup →
    (nubAux acc xs).Nodup ∧ ∀ x, x ∈ nubAux acc xs ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs with
  | nil => intro acc h; simpa [nubAux] using h
  | cons y xs ih =>
    intro acc h
    by_cases hy : y ∈ acc
    · rw [nubAux, if_pos hy]
      refine ⟨(ih acc h).1, fun x => ?_⟩
      rw [(ih acc h).2]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl hy
          · exact Or.inr h
    · rw [nubAux, if_neg hy]
      have h' : (y :: acc).Nodup := List.nodup_cons.2 ⟨hy, h⟩
      refine ⟨(ih _ h').1, fun x => ?_⟩
      rw [(ih _ h').2]
      simp only [List.mem_cons]
      tauto

theorem sum_Out {M : Type*} [AddCommMonoid M] (B : BRecord) (F : Z3 → M) :
    ∑ l ∈ B.Out, F l = ((nub B.outList).map F).sum := by
  obtain ⟨hn, hm⟩ := nubAux_spec B.outList [] List.nodup_nil
  have : B.Out = (nub B.outList).toFinset := by
    ext x; simp [BRecord.Out, nub, hm]
  rw [this, List.sum_toFinset _ (show (nub B.outList).Nodup from hn)]

/-! ### The integer coefficients -/

theorem derivL_eq (m : ℕ → ℤ) (j : ℕ) : derivL m j = derivT m j := by
  simp only [derivL, derivT, sumR_eq]

theorem elevL_eq (m : ℕ → ℤ) (j : ℕ) : elevL m j = elev m j := by
  simp only [elevL, elev, sumR_eq]

namespace BRecord

variable (B : BRecord)

theorem convL_eq (c p q j a : ℕ) : B.convL c p q j a = B.conv c p q j a := by
  simp only [convL, conv, sumR_eq]

theorem zL_eq (c : ℕ) (l : Z3) (j a : ℕ) : B.zL c (B.hitsL B.pairsL l) j a = B.Z c l j a := by
  simp only [zL, hitsL, pairsL, Z, sum_filter_map, sum_flatMap_map, List.map_map,
    Function.comp_def, sum_map_range, convL_eq, ite_and, decide_eq_true_eq]

theorem tL_eq (c : ℕ) (l : Z3) (j a : ℕ) : B.tL c l j a = B.T c l j a := by
  simp only [tL, T, sumR_eq, derivL_eq]

theorem eL_eq (c : ℕ) (l : Z3) (j a : ℕ) : B.eL c l j a = B.E c l j a := by
  simp only [eL, E, sumR_eq, elevL_eq]

theorem slots_row (c : ℕ) (l : Z3) {j : ℕ} (hj : j < 13) :
    (B.slots c B.pairsL l).getD j [] =
      (List.range 3).map fun a => (B.Zp c l j a, B.T c l j a, B.E c l j a) := by
  have hz : ∀ b < 3, ((List.range 3).map fun b => B.zL c (B.hitsL B.pairsL l) j b).getD b 0 =
      B.Z c l j b := fun b hb => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
    simp [zL_eq]
  simp only [slots]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]
  refine List.map_congr_left fun a ha => ?_
  have hs : ∑ b ∈ range 3, cmp (wave l) b *
      ((List.range 3).map fun b => B.zL c (B.hitsL B.pairsL l) j b).getD b 0 =
      ∑ b ∈ range 3, cmp (wave l) b * B.Z c l j b :=
    sum_congr rfl fun b hb => by rw [hz b (mem_range.1 hb)]
  rw [hz a (List.mem_range.1 ha), tL_eq, eL_eq, Zp, sumR_eq, hs]

end BRecord

/-! ### Rationals and the pinned `pi` -/

theorem qabs_cast (q : ℚ) : ((qabs q : ℚ) : ℝ) = |(q : ℝ)| := by
  unfold qabs
  split_ifs with h
  · rw [abs_of_neg (by exact_mod_cast h)]; push_cast; rfl
  · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 h)]

theorem qabs_nonneg (q : ℚ) : 0 ≤ qabs q := by
  unfold qabs; split_ifs with h <;> linarith

theorem sigmaQ_cast (e : ℤ) (d : ℕ) : ((sigmaQ e d : ℚ) : ℝ) = (2 : ℝ) ^ e / d := by
  unfold sigmaQ
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    push_cast; simp
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.1 h))
    subst hn
    push_cast
    simp [zpow_neg, div_eq_mul_inv, mul_comm]

/-- The first-order enclosure of `|α + β pi + γ pi^2|` at the pinned `pi`. -/
theorem pi_encl (α β γ : ℝ) :
    |α + β * Real.pi + γ * Real.pi ^ 2| ≤ |α + β * piLo + γ * (piLo * piLo)| +
      (|β| + 2 * |γ| * piHi) * (piHi - piLo) := by
  have h0 := piLo_nonneg
  have h1 := piLo_lt
  have h2 := lt_piHi
  have hd : 0 ≤ Real.pi - piLo := by linarith
  have hs : 0 ≤ Real.pi + piLo := by linarith
  have e : α + β * Real.pi + γ * Real.pi ^ 2 = (α + β * piLo + γ * (piLo * piLo)) +
      (β * (Real.pi - piLo) + γ * ((Real.pi - piLo) * (Real.pi + piLo))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg hs]
  have hb := abs_nonneg β
  have hg := abs_nonneg γ
  have k : (Real.pi - piLo) * (Real.pi + piLo) ≤ (piHi - piLo) * (2 * piHi) :=
    mul_le_mul (by linarith) (by linarith) hs (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left k hg, mul_le_mul_of_nonneg_left (show Real.pi - piLo ≤
    piHi - piLo by linarith) hb]

theorem slotBound_cast (p : ℚ × ℚ × ℚ) : ((slotBound p : ℚ) : ℝ) =
    |(p.1 : ℝ) + p.2.1 * piLo + p.2.2 * (piLo * piLo)| +
      (|(p.2.1 : ℝ)| + 2 * |(p.2.2 : ℝ)| * piHi) * (piHi - piLo) := by
  simp only [slotBound]
  push_cast
  rw [qabs_cast, qabs_cast, qabs_cast]
  push_cast; ring

theorem slotBound_le (p : ℚ × ℚ × ℚ) : ((slotBound p : ℚ) : ℝ) ≤ (slotU p : ℝ) / 2 ^ 32 := by
  have hb : 0 ≤ slotBound p := by
    have : piLo ≤ piHi := by unfold piLo piHi; norm_num
    unfold slotBound
    have := qabs_nonneg p.2.1
    have := qabs_nonneg p.2.2
    have := qabs_nonneg (p.1 + p.2.1 * piLo + p.2.2 * (piLo * piLo))
    have : (0 : ℚ) ≤ piHi := by unfold piHi; norm_num
    have : 0 ≤ piHi - piLo := by linarith
    positivity
  have hc : (2 : ℚ) ^ 32 * slotBound p ≤ (((2 : ℚ) ^ 32 * slotBound p).ceil : ℚ) := Rat.le_ceil
  have hn : 0 ≤ ((2 : ℚ) ^ 32 * slotBound p).ceil := by
    have : (0 : ℚ) ≤ ((2 : ℚ) ^ 32 * slotBound p).ceil := le_trans (by positivity) hc
    exact_mod_cast this
  have hU : ((slotU p : ℕ) : ℚ) = (((2 : ℚ) ^ 32 * slotBound p).ceil : ℚ) := by
    rw [slotU]; exact_mod_cast Int.toNat_of_nonneg hn
  rw [le_div_iff₀ (by positivity)]
  have : ((2 : ℚ) ^ 32 * slotBound p : ℚ) ≤ ((slotU p : ℕ) : ℚ) := hU ▸ hc
  have := (Rat.cast_le (K := ℝ)).2 this
  push_cast at this
  linarith

/-! ### Soundness -/

namespace BRecord

variable (B : BRecord)

/-- The real coefficient is `sigma/C(12, j)` times the slot polynomial at `pi`. -/
theorem rcoef_eq (c : ℕ) (l : Z3) (j a : ℕ) :
    B.rcoef c l j a = ((sigmaQ B.e B.d : ℚ) : ℝ) / b12 j *
      (((slotPoly B.h (sigmaQ B.e B.d) (nn l) (B.Zp c l j a, B.T c l j a, B.E c l j a)).1 : ℝ) +
        (slotPoly B.h (sigmaQ B.e B.d) (nn l) (B.Zp c l j a, B.T c l j a, B.E c l j a)).2.1 *
          Real.pi +
        (slotPoly B.h (sigmaQ B.e B.d) (nn l) (B.Zp c l j a, B.T c l j a, B.E c l j a)).2.2 *
          Real.pi ^ 2) := by
  simp only [rcoef, slotPoly, sigma, ← sigmaQ_cast]
  push_cast
  ring

theorem rcoef_sq_le (c : ℕ) (l : Z3) {j : ℕ} (hj : j < 13) (a : ℕ) :
    B.rcoef c l j a ^ 2 ≤ ((sigmaQ B.e B.d : ℚ) : ℝ) ^ 2 / (b12 j : ℝ) ^ 2 / 2 ^ 64 *
      (slotU (slotPoly B.h (sigmaQ B.e B.d) (nn l)
        (B.Zp c l j a, B.T c l j a, B.E c l j a)) : ℝ) ^ 2 := by
  set p := slotPoly B.h (sigmaQ B.e B.d) (nn l) (B.Zp c l j a, B.T c l j a, B.E c l j a)
  have hC : (0 : ℝ) < b12 j := by exact_mod_cast b12_pos j hj
  have hx : |(p.1 : ℝ) + p.2.1 * Real.pi + p.2.2 * Real.pi ^ 2| ≤ (slotU p : ℝ) / 2 ^ 32 :=
    (pi_encl _ _ _).trans ((slotBound_cast p).symm ▸ slotBound_le p)
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs, div_pow] at hx2
  rw [rcoef_eq, mul_pow, div_pow]
  calc _ ≤ ((sigmaQ B.e B.d : ℚ) : ℝ) ^ 2 / (b12 j : ℝ) ^ 2 * ((slotU p : ℝ) ^ 2 / (2 ^ 32) ^ 2) :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
    _ = _ := by ring

/-- Soundness of the reference checker. -/
theorem checkCellRef_sound {c : ℕ} (h : B.checkCellRef c = true) : B.DefectSpec c := by
  simp only [checkCellRef, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨_, hε⟩, _⟩, hj⟩ := h
  refine ⟨hε, fun j hj13 => ?_⟩
  have hc := hj j hj13
  set σ := sigmaQ B.e B.d
  have hC : (0 : ℝ) < b12 j := by exact_mod_cast b12_pos j hj13
  have hJ : ((B.jSum σ (B.table c) j : ℕ) : ℝ) = ∑ l ∈ B.Out, ∑ a ∈ range 3,
      (slotU (slotPoly B.h σ (nn l) (B.Zp c l j a, B.T c l j a, B.E c l j a)) : ℝ) ^ 2 := by
    rw [sum_Out, jSum, table, Nat.cast_list_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply]
    rw [B.slots_row c l hj13, List.map_map, Nat.cast_list_sum, List.map_map, sum_map_range]
    simp
  have hq := (Rat.cast_le (K := ℝ)).2 hc
  push_cast at hq
  calc 2 * (problem.vol : ℝ) * ∑ l ∈ B.Out, ∑ a ∈ range 3, B.rcoef c l j a ^ 2
      ≤ 2 * (problem.vol : ℝ) * ∑ l ∈ B.Out, ∑ a ∈ range 3,
          (σ : ℝ) ^ 2 / (b12 j : ℝ) ^ 2 / 2 ^ 64 *
            (slotU (slotPoly B.h σ (nn l) (B.Zp c l j a, B.T c l j a, B.E c l j a)) : ℝ) ^ 2 := by
        gcongr with l _ a _
        · norm_num [problem]
        · exact B.rcoef_sq_le c l hj13 a
    _ = 2 * (problem.vol : ℝ) * (σ : ℝ) ^ 2 * ((B.jSum σ (B.table c) j : ℕ) : ℝ) /
          ((b12 j : ℝ) ^ 2 * 2 ^ 64) := by
        rw [hJ]
        simp only [mul_sum, sum_div]
        exact sum_congr rfl fun l _ => sum_congr rfl fun a _ => by ring
    _ ≤ (B.epsC c : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (problem.vol : ℝ) = ((problem.vol : ℚ) : ℝ) := rfl
        nlinarith [hq]

/-- The checker also certifies the solenoidality of the cell's controls. -/
theorem checkCellRef_solenoidal {c : ℕ} (h : B.checkCellRef c = true) : B.solOk c = true := by
  simp only [checkCellRef, Bool.and_eq_true] at h
  exact h.1.2

end BRecord

/-! ### A tiny instance

Two rows `(1, 0, 0)`, `(0, 1, 0)`, one cell of width `1/10`, scale `2^-2/3`, solenoidal controls
`(0, k + 1, 2 - k)` and `(1 + k, 0, k)`: four outputs, four admitted pairs, nonzero `Zp`, `T`
and `E`. The largest `2 |T| sigma^2 sum U^2/(C(12, j)^2 2^64)` is about `6555`, so `eps = 100`
passes and `eps = 50` fails. -/

/-- Little-endian `i64` bytes. -/
def encI64 (xs : List ℤ) : ByteArray :=
  ⟨(xs.flatMap fun x => (List.range 8).map fun i => UInt8.ofNat ((x % 2 ^ 64).toNat / 256 ^ i % 256)).toArray⟩

/-- The controls of `tiny`, control-major. -/
def tinyControls : List ℤ :=
  (List.range 7).flatMap fun (k : ℕ) => [0, (k : ℤ) + 1, 2 - (k : ℤ), 1 + (k : ℤ), 0, (k : ℤ)]

/-- The tiny record with defect bound `ε`. -/
def tiny (ε : ℚ) : BRecord where
  bytes := encI64 tinyControls
  problemId := .empty
  support := 1
  cells := 1
  h := 1 / 10
  horizon := 1 / 10
  rho := 1 / 50
  e := -2
  d := 3
  rows := #[(1, 0, 0), (0, 1, 0)]
  bounds := #[(0, 0, 0)]
  eps := #[ε]
  ctrl := 0
  trailer := .empty

theorem tiny_accept : (tiny 100).checkCellRef 0 = true := by decide +kernel

theorem tiny_reject : (tiny 50).checkCellRef 0 = false := by decide +kernel

example : (tiny 100).DefectSpec 0 := BRecord.checkCellRef_sound _ tiny_accept

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.checkCellRef_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.checkCellRef_sound

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.checkCellRef_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.checkCellRef_solenoidal

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.tiny_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.tiny_accept

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.tiny_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.tiny_reject
