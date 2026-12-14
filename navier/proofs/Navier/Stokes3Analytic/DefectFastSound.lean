import Navier.Stokes3Analytic.DefectFastSlots

/-! The fast defect checker refines the reference checker.

`checkCellFast_sound : buildFrame R = some F -> checkCellFast F c = true -> R.checkCellRef c = true`
for every record `R` (in particular `decode B = some R`), and `checkCellFast_spec` gives
`DefectSpec`. `frame_facts` reads off a built frame what the checks `Frame.ok` and the bucket fold
guarantee (`FrameFacts`: `look` inverts the numbering, rows land on outputs naming them, every
output has `|n|^2 > 0` and a row or a pair, every admitted pair lands on an output with its sum,
each bucket is the filter of `pairsL` by `look`); it does not use how the table was built. Then a
bucket is `hitsL pairsL l` packed (`hits`), `T`, `E` read the one row of `l` (`tF_eq`, `eF_eq`),
and `slots_fast_eq`: every output's `outSlots` is `slots c pairsL l`, exactly. The outputs are a
permutation of `nub outList` (`keys_perm`), `slotUF >= slotU` (`slotU_le_slotUF`, from the
integer form `slotBound_eq` of `slotBound` over its common denominator), so the fast sums bound
the reference ones (`jSum_le`) and the 13 comparisons transfer. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset SchurReplay

/-! ### The frame -/

namespace BRecord

variable (R : BRecord)

theorem pairFold_eq {α : Type} (f : α → ℕ × ℕ → α) (init : α) :
    R.pairFold f init = R.pairsL.foldl f init := by
  unfold pairFold pairsL
  rw [List.foldl_flatMap]
  congr 1
  funext acc p
  rw [List.foldl_map, List.foldl_filter]

theorem mem_pairsL {pq : ℕ × ℕ} (h : pq ∈ R.pairsL) : pq.1 < 2 * R.R ∧ pq.2 < 2 * R.R := by
  simp only [pairsL, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨p, hp, q, ⟨hq, -⟩, rfl⟩ := h
  exact ⟨hp, hq⟩

theorem modify_getD {α : Type*} (A : Array α) (o o' : ℕ) (g : α → α) (d : α) (ho : o < A.size) :
    (A.modify o' g).getD o d = if o' = o then g (A.getD o d) else A.getD o d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using ho),
    Array.getElem_modify, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ho]
  rfl

/-- The bucket fold: sizes, contents and the flag. -/
theorem bucket_fold (lk : Z3 → ℕ) (ks : Array Z3) : ∀ (xs : List (ℕ × ℕ))
    (A : Array (Array PairE)) (ok : Bool),
    (xs.foldl (R.bucket lk ks) (A, ok)).1.size = A.size ∧
    (∀ o < A.size, ((xs.foldl (R.bucket lk ks) (A, ok)).1.getD o #[]).toList =
      (A.getD o #[]).toList ++ (xs.filter fun pq => lk (R.pkey pq) = o).map mkPair) ∧
    ((xs.foldl (R.bucket lk ks) (A, ok)).2 = true → ok = true ∧
      ∀ pq ∈ xs, lk (R.pkey pq) < ks.size ∧ ks.getD (lk (R.pkey pq)) (0, 0, 0) = R.pkey pq) := by
  intro xs
  induction xs with
  | nil => intro A ok; simp
  | cons x xs ih =>
    intro A ok
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (A.modify (lk (R.pkey x)) (·.push (mkPair x)))
      (ok && decide (lk (R.pkey x) < ks.size) && decide (ks.getD (lk (R.pkey x)) (0, 0, 0) = R.pkey x))
    have hb : R.bucket lk ks (A, ok) x = (A.modify (lk (R.pkey x)) (·.push (mkPair x)),
        ok && decide (lk (R.pkey x) < ks.size) &&
          decide (ks.getD (lk (R.pkey x)) (0, 0, 0) = R.pkey x)) := rfl
    rw [hb]
    refine ⟨by rw [h1, Array.size_modify], ?_, ?_⟩
    · intro o ho
      rw [h2 o (by rw [Array.size_modify]; exact ho),
        modify_getD _ _ _ _ _ ho]
      by_cases hx : lk (R.pkey x) = o
      · rw [if_pos hx, Array.toList_push, List.filter_cons_of_pos (by simpa using hx)]
        simp
      · rw [if_neg hx, List.filter_cons_of_neg (by simpa using hx)]
    · intro h
      obtain ⟨hok, hr⟩ := h3 h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨hok.1.1, fun pq hpq => ?_⟩
      rcases List.mem_cons.1 hpq with rfl | hpq
      · exact ⟨hok.1.2, hok.2⟩
      · exact hr pq hpq

end BRecord

theorem buildFrame_spec {R : BRecord} {F : Frame} (h : buildFrame R = some F) :
    R.pre = true ∧ ∃ (lk : Z3 → ℕ) (ks : Array Z3) (ri : Array ℕ),
      (R.pairFold (R.bucket lk ks) (Array.replicate ks.size #[], true)).2 = true ∧
      F = ⟨R, Array.ofFn (n := 2 * R.R) fun i => mkW (wave (R.sig i)),
        Array.ofFn (n := ks.size) fun o => (⟨ks[o], ri.getD o R.R,
          (R.pairFold (R.bucket lk ks) (Array.replicate ks.size #[], true)).1.getD o #[]⟩ : OutF)⟩ ∧
      F.ok lk = true := by
  unfold buildFrame at h
  split at h
  next hpre =>
    split at h
    · contradiction
    · dsimp only at h
      split_ifs at h with accepted
      simp only [Bool.and_eq_true] at accepted
      cases h
      exact ⟨hpre, _, _, _, accepted.1, rfl, accepted.2⟩
  · contradiction

/-- What the soundness proof reads off a built frame. -/
structure FrameFacts (R : BRecord) (F : Frame) (lk : Z3 → ℕ) : Prop where
  record : F.record = R
  pre : R.pre = true
  waves : R.WavesOk F.waves
  inv : ∀ o < F.outs.size, lk (F.outs.getD o default).key = o
  rows : ∀ r < R.R, lk (R.row r) < F.outs.size ∧ (F.outs.getD (lk (R.row r)) default).row = r
  outs : ∀ o < F.outs.size, 0 < nn (F.outs.getD o default).key ∧
    ((F.outs.getD o default).row < R.R → R.row (F.outs.getD o default).row = (F.outs.getD o default).key) ∧
    (¬ (F.outs.getD o default).row < R.R → 0 < (F.outs.getD o default).pairs.size)
  pairs : ∀ pq ∈ R.pairsL, lk (R.pkey pq) < F.outs.size ∧
    (F.outs.getD (lk (R.pkey pq)) default).key = R.pkey pq
  bucket : ∀ o < F.outs.size, (F.outs.getD o default).pairs.toList =
    (R.pairsL.filter fun pq => lk (R.pkey pq) = o).map mkPair

theorem frame_facts {R : BRecord} {F : Frame} (h : buildFrame R = some F) :
    ∃ lk, FrameFacts R F lk := by
  obtain ⟨hpre, lk, ks, ri, hok2, rfl, hok⟩ := buildFrame_spec h
  refine ⟨lk, ?_⟩
  set bo := R.pairFold (R.bucket lk ks) (Array.replicate ks.size #[], true)
  have hsz : (Array.ofFn (n := ks.size) fun o => (⟨ks[o], ri.getD o R.R, bo.1.getD o #[]⟩ : OutF)).size
      = ks.size := Array.size_ofFn
  have hget : ∀ o < ks.size, (Array.ofFn (n := ks.size) fun o =>
      (⟨ks[o], ri.getD o R.R, bo.1.getD o #[]⟩ : OutF)).getD o default =
      ⟨ks.getD o (0, 0, 0), ri.getD o R.R, bo.1.getD o #[]⟩ := fun o ho => by
    rw [getD_ofFn _ _ ho]
    simp [Array.getD_eq_getD_getElem?, ho, Fin.getElem_fin]
  obtain ⟨bs, bc, bf⟩ := R.bucket_fold lk ks R.pairsL (Array.replicate ks.size #[]) true
  rw [← R.pairFold_eq] at bs bc bf
  obtain ⟨-, bp⟩ := bf hok2
  simp only [Frame.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Array.all_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  simp only [hsz] at h1 h2 h3
  refine ⟨rfl, hpre, fun q hq => ?_, fun o ho => h1 o (by simpa [hsz] using ho), fun r hr => ?_,
    fun o ho => ?_, fun pq hpq => ?_, fun o ho => ?_⟩
  · rw [getD_ofFn _ _ hq]
  · exact ⟨by simpa [hsz] using (h2 r hr).1, (h2 r hr).2⟩
  · have ho' : o < ks.size := by simpa [hsz] using ho
    have := h3 o ho'
    rw [show (Array.ofFn (n := ks.size) fun o => (⟨ks[o], ri.getD o R.R, bo.1.getD o #[]⟩ : OutF))[o]
      = (Array.ofFn (n := ks.size) fun o => (⟨ks[o], ri.getD o R.R, bo.1.getD o #[]⟩ : OutF)).getD o
        default by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem]; rfl] at this
    obtain ⟨hn, hr⟩ := this
    refine ⟨hn, fun hlt => ?_, fun hlt => ?_⟩
    · rw [if_pos hlt] at hr; simpa using hr
    · rw [if_neg hlt] at hr; simpa using hr
  · obtain ⟨hl, hk⟩ := bp pq hpq
    refine ⟨by simpa [hsz] using hl, ?_⟩
    simp only
    rw [hget _ hl]
    exact hk
  · have ho' : o < ks.size := by simpa [hsz] using ho
    simp only
    rw [hget _ ho']
    simp only
    rw [bc o (by simpa using ho')]
    simp [Array.getD_eq_getD_getElem?, ho']

/-! ### The rounding -/

theorem qabs_eq (q : ℚ) : qabs q = |q| := by
  unfold qabs; split_ifs with h
  · rw [abs_of_neg h]
  · rw [abs_of_nonneg (not_lt.1 h)]

/-- `slotBound (slotPoly ...)` over its integer common denominator. -/
theorem slotBound_eq {h σ : ℚ} (hh : 0 < h) (hσ : 0 < σ) {n2 : ℤ} (hn : 0 < n2) (x : ℤ × ℤ × ℤ) :
    slotBound (slotPoly h σ n2 x) =
      (((((slotK h σ n2.toNat).cA * x.2.1 + (slotK h σ n2.toNat).cB * x.1 +
        (slotK h σ n2.toNat).cG * x.2.2).natAbs + (slotK h σ n2.toNat).cZ * x.1.natAbs +
          (slotK h σ n2.toNat).cE * x.2.2.natAbs : ℕ) : ℚ) / ((slotK h σ n2.toNat).M : ℚ)) := by
  obtain ⟨Z, T, E⟩ := x
  have hnum : (0 : ℤ) < h.num := Rat.num_pos.2 hh
  have snum : (0 : ℤ) < σ.num := Rat.num_pos.2 hσ
  have ea : ((h.num.toNat : ℕ) : ℚ) = (h.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum.le
  have es : ((σ.num.toNat : ℕ) : ℚ) = (σ.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg snum.le
  have em : ((n2.toNat : ℕ) : ℚ) = (n2 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hh' : h = ((h.num.toNat : ℕ) : ℚ) / (h.den : ℚ) := by rw [ea]; exact (Rat.num_div_den h).symm
  have hσ' : σ = ((σ.num.toNat : ℕ) : ℚ) / (σ.den : ℚ) := by rw [es]; exact (Rat.num_div_den σ).symm
  simp only [slotBound, slotPoly, slotK, piL, problem, qabs_eq]
  set a := h.num.toNat
  set b := h.den
  set s := σ.num.toNat
  set t := σ.den
  set m := n2.toNat
  rw [hh', hσ', ← em]
  have ha : (0 : ℚ) < a := by have : 0 < a := by omega
                              exact_mod_cast this
  have hb : (0 : ℚ) < b := by exact_mod_cast h.den_pos
  have hs : (0 : ℚ) < s := by have : 0 < s := by omega
                              exact_mod_cast this
  have ht : (0 : ℚ) < t := by exact_mod_cast σ.den_pos
  have hm : (0 : ℚ) < m := by have : 0 < m := by omega
                              exact_mod_cast this
  have hM : (0 : ℚ) < (a * t * 15 * m * 4500 * 10 ^ 40 : ℕ) := by push_cast; positivity
  set X : ℤ := ((6 * b * t * 15 * m * 4500 * 10 ^ 40 : ℕ) : ℤ) * T +
    ((s * 314159265358979323846 * a * 4500 * 10 ^ 20 : ℕ) : ℤ) * Z +
    ((m * m * 314159265358979323846 * 314159265358979323846 * a * t * 15 : ℕ) : ℤ) * E with hX
  have P1 : 6 / ((a : ℚ) / b) * T + Z * ((s : ℚ) / t) / ((15 : ℕ) * (m : ℚ)) * piLo +
      1 / 20 * (m : ℚ) / ((15 : ℕ) * (15 : ℕ)) * E * (piLo * piLo) =
      (X : ℚ) / (a * t * 15 * m * 4500 * 10 ^ 40 : ℕ) := by
    rw [hX]; unfold piLo; push_cast; field_simp; ring
  have P2 : |Z * ((s : ℚ) / t) / ((15 : ℕ) * (m : ℚ))| * (piHi - piLo) =
      ((s * a * 4500 * 10 ^ 20 * Z.natAbs : ℕ) : ℚ) / (a * t * 15 * m * 4500 * 10 ^ 40 : ℕ) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (s : ℚ) / t),
      abs_of_pos (by positivity : (0 : ℚ) < ((15 : ℕ) : ℚ) * m)]
    unfold piLo piHi; push_cast [Nat.cast_natAbs]; field_simp; ring
  have P3 : 2 * |1 / 20 * (m : ℚ) / ((15 : ℕ) * (15 : ℕ)) * E| * piHi * (piHi - piLo) =
      ((2 * m * m * (314159265358979323846 + 1) * a * t * 15 * E.natAbs : ℕ) : ℚ) /
        (a * t * 15 * m * 4500 * 10 ^ 40 : ℕ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 1 / 20 * (m : ℚ) / ((15 : ℕ) * (15 : ℕ)))]
    unfold piLo piHi; push_cast [Nat.cast_natAbs]; field_simp; ring
  rw [P1, abs_div, abs_of_pos hM, add_mul, P2, P3]
  rw [← add_div, ← add_div]
  congr 1
  rw [hX]
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  ring

theorem slotU_le_slotUF {h σ : ℚ} (hh : 0 < h) (hσ : 0 < σ) {n2 : ℤ} (hn : 0 < n2)
    (x : ℤ × ℤ × ℤ) : slotU (slotPoly h σ n2 x) ≤ slotUF (slotK h σ n2.toNat) x := by
  have hM : 0 < (slotK h σ n2.toNat).M := by
    have : 0 < h.num.toNat := by have := Rat.num_pos.2 hh; omega
    have : 0 < n2.toNat := by omega
    simp only [slotK]
    have := σ.den_pos
    positivity
  unfold slotU slotUF
  rw [slotBound_eq hh hσ hn x]
  generalize (slotK h σ n2.toNat).M = M at hM ⊢
  generalize ((slotK h σ n2.toNat).cA * x.2.1 + (slotK h σ n2.toNat).cB * x.1 +
    (slotK h σ n2.toNat).cG * x.2.2).natAbs + (slotK h σ n2.toNat).cZ * x.1.natAbs +
      (slotK h σ n2.toNat).cE * x.2.2.natAbs = N
  have hq : 4294967296 * N ≤ M * ((4294967296 * N + M - 1) / M) := by
    have h1 := Nat.div_add_mod (4294967296 * N + M - 1) M
    have h2 := Nat.mod_lt (4294967296 * N + M - 1) hM
    generalize M * ((4294967296 * N + M - 1) / M) = Q at h1 ⊢
    omega
  generalize (4294967296 * N + M - 1) / M = q at hq ⊢
  rw [Int.toNat_le, Rat.ceil_le_iff]
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  rw [show ((2 : ℚ) ^ 32 * ((N : ℚ) / M)) = ((4294967296 * N : ℕ) : ℚ) / M by push_cast; ring,
    div_le_iff₀ hMq]
  have : ((4294967296 * N : ℕ) : ℚ) ≤ ((M * q : ℕ) : ℚ) := by exact_mod_cast hq
  push_cast at this ⊢
  linarith

/-! ### Rows, buckets and outputs -/

theorem derivL_congr {m m' : ℕ → ℤ} (h : ∀ k < 7, m k = m' k) (j : ℕ) : derivL m j = derivL m' j := by
  simp only [derivL, sumR_eq]
  refine sum_congr rfl fun k hk => sum_congr rfl fun t _ => ?_
  have hk := mem_range.1 hk
  rw [h k (by omega), h (k + 1) (by omega)]

theorem elevL_congr {m m' : ℕ → ℤ} (h : ∀ k < 7, m k = m' k) (j : ℕ) : elevL m j = elevL m' j := by
  simp only [elevL, sumR_eq]
  refine sum_congr rfl fun i hi => sum_congr rfl fun k _ => ?_
  rw [h i (mem_range.1 hi)]

namespace BRecord

variable (R : BRecord)

theorem pre_facts (h : R.pre = true) :
    2 * R.R < 4294967296 ∧ R.WaveOk ∧ 0 < R.h ∧ 0 < sigmaQ R.e R.d := by
  simp only [pre, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨-, h2⟩, hrows⟩, -⟩, hh⟩, hs⟩, -⟩ := h
  refine ⟨h2, fun r hr b hb => ?_, hh, hs⟩
  have := (hrows r hr).2 b hb
  have e : R.row r = R.rows[r] := by
    rw [row, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show r < R.rows.size from hr)]
    rfl
  rw [e]; exact this

/-- The preflight's last check: every row is a positive representative. -/
theorem pre_pos (h : R.pre = true) : ∀ r < R.R, positive (R.row r) = true := by
  simp only [pre, Bool.and_eq_true, Array.all_eq_true] at h
  intro r hr
  rw [row, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show r < R.rows.size from hr),
    Option.getD_some]
  exact h.2 r hr

theorem mem_outList {x : Z3} :
    x ∈ R.outList ↔ (∃ r < R.R, R.row r = x) ∨ ∃ pq ∈ R.pairsL, R.pkey pq = x := by
  unfold outList
  rw [List.mem_append]
  apply or_congr
  · rw [Array.mem_toList_iff, Array.mem_iff_getElem]
    constructor
    · rintro ⟨r, hr, e⟩
      exact ⟨r, hr, by rw [← e]; simp [row, Array.getD_eq_getD_getElem?, hr]⟩
    · rintro ⟨r, hr, e⟩
      have hr' : r < R.rows.size := hr
      exact ⟨r, hr', by rw [← e]; simp [row, Array.getD_eq_getD_getElem?, hr']⟩
  · simp only [pairsL, pkey, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      exact ⟨(p, q), ⟨p, hp, q, hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
      exact ⟨p, hp, q, hq, rfl⟩

end BRecord

namespace FrameFacts

variable {R : BRecord} {F : Frame} {lk : Z3 → ℕ} (H : FrameFacts R F lk)
include H

theorem hits {o : ℕ} (ho : o < F.outs.size) : (F.outs.getD o default).pairs.toList =
    (R.hitsL R.pairsL (F.outs.getD o default).key).map mkPair := by
  rw [H.bucket o ho, BRecord.hitsL]
  congr 1
  apply List.filter_congr
  intro pq hpq
  obtain ⟨h1, h2⟩ := H.pairs pq hpq
  simp only [decide_eq_decide]
  constructor
  · intro e; rw [e] at h2; exact h2.symm
  · intro e; rw [show R.pkey pq = _ from e]; exact H.inv o ho

theorem row_unique {o : ℕ} (ho : o < F.outs.size) {r : ℕ} (hr : r < R.R)
    (e : R.row r = (F.outs.getD o default).key) : (F.outs.getD o default).row = r := by
  have := (H.rows r hr).2
  rwa [e, H.inv o ho] at this

theorem pairsIn {o : ℕ} (ho : o < F.outs.size) : R.PairsIn (F.outs.getD o default).pairs := by
  have h32 := (R.pre_facts H.pre).1
  intro t ht
  have hl : t < (R.hitsL R.pairsL (F.outs.getD o default).key).length := by
    have := congrArg List.length (H.hits ho)
    rw [Array.length_toList, List.length_map] at this
    omega
  have hm := List.getElem_mem hl
  have hp := R.mem_pairsL (List.mem_filter.1 hm).1
  have e : (F.outs.getD o default).pairs.getD t default =
      mkPair (R.hitsL R.pairsL (F.outs.getD o default).key)[t] := by
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, H.hits ho, List.getElem?_map,
      List.getElem?_eq_getElem hl]
    rfl
  rw [e, (toNat_mkPair _ (by omega) (by omega)).1, (toNat_mkPair _ (by omega) (by omega)).2]
  exact hp

theorem tF_eq {o : ℕ} (ho : o < F.outs.size) (c : ℕ) {a : ℕ} (ha : a < 3) (j : ℕ) :
    tF R (decodeCell R.bytes R c) (F.outs.getD o default).row j a =
      R.tL c (F.outs.getD o default).key j a := by
  unfold tF BRecord.tL
  rw [sumR_eq]
  by_cases hr : (F.outs.getD o default).row < R.R
  · rw [if_pos hr, sum_eq_single (F.outs.getD o default).row]
    · rw [if_pos ((H.outs o ho).2.1 hr)]
      exact derivL_congr (fun k hk => R.ms_getD rfl c hr ha hk) j
    · intro r hr' hne
      rw [if_neg]
      intro e
      exact hne (H.row_unique ho (mem_range.1 hr') e).symm
    · intro h; exact absurd (mem_range.2 hr) h
  · rw [if_neg hr]
    symm
    refine sum_eq_zero fun r hr' => ?_
    rw [if_neg]
    intro e
    have := H.row_unique ho (mem_range.1 hr') e
    exact hr (this ▸ mem_range.1 hr')

theorem eF_eq {o : ℕ} (ho : o < F.outs.size) (c : ℕ) {a : ℕ} (ha : a < 3) (j : ℕ) :
    eF R (decodeCell R.bytes R c) (F.outs.getD o default).row j a =
      R.eL c (F.outs.getD o default).key j a := by
  unfold eF BRecord.eL
  rw [sumR_eq]
  by_cases hr : (F.outs.getD o default).row < R.R
  · rw [if_pos hr, sum_eq_single (F.outs.getD o default).row]
    · rw [if_pos ((H.outs o ho).2.1 hr)]
      rw [elevL_congr (fun k hk => R.ms_getD rfl c hr ha hk) j]
    · intro r hr' hne
      rw [if_neg]
      intro e
      exact hne (H.row_unique ho (mem_range.1 hr') e).symm
    · intro h; exact absurd (mem_range.2 hr) h
  · rw [if_neg hr]
    symm
    refine sum_eq_zero fun r hr' => ?_
    rw [if_neg]
    intro e
    have := H.row_unique ho (mem_range.1 hr') e
    exact hr (this ▸ mem_range.1 hr')

/-- The core: an output's fast slots are the reference slots of its frequency. -/
theorem slots_fast_eq {o : ℕ} (ho : o < F.outs.size) (c : ℕ) :
    outSlots F (decodeCell R.bytes R c) (F.outs.getD o default) =
      R.slots c R.pairsL (F.outs.getD o default).key := by
  obtain ⟨h32, hW, -, -⟩ := R.pre_facts H.pre
  have hsm : ∀ pq ∈ R.hitsL R.pairsL (F.outs.getD o default).key, pq.1 < 2 * R.R ∧ pq.2 < 2 * R.R :=
    fun pq hpq => R.mem_pairsL (List.mem_filter.1 hpq).1
  unfold outSlots BRecord.slots
  rw [H.record]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  have hz := R.slotZ_zL rfl hW H.waves c (H.pairsIn ho) (H.hits ho) hsm h32 (j := j) (by omega)
  dsimp only
  rw [hz]
  refine List.map_congr_left fun a ha => ?_
  have ha := List.mem_range.1 ha
  rw [H.tF_eq ho c ha j, H.eF_eq ho c ha j]
  rfl

/-- The frame's outputs are a permutation of the reference outputs. -/
theorem keys_perm :
    ((List.range F.outs.size).map fun o => (F.outs.getD o default).key).Perm (nub R.outList) := by
  obtain ⟨hnd, hmem⟩ := nubAux_spec R.outList [] List.nodup_nil
  refine (List.perm_ext_iff_of_nodup ?_ hnd).2 fun x => ?_
  · refine List.Nodup.map_on (fun x hx y hy e => ?_) List.nodup_range
    have := congrArg lk e
    rwa [H.inv x (List.mem_range.1 hx), H.inv y (List.mem_range.1 hy)] at this
  · rw [show x ∈ nubAux [] R.outList ↔ x ∈ R.outList by simp [hmem], R.mem_outList, List.mem_map]
    constructor
    · rintro ⟨o, ho, rfl⟩
      have ho := List.mem_range.1 ho
      by_cases hr : (F.outs.getD o default).row < R.R
      · exact Or.inl ⟨_, hr, (H.outs o ho).2.1 hr⟩
      · right
        have hpos := (H.outs o ho).2.2 hr
        have hl := congrArg List.length (H.hits ho)
        rw [Array.length_toList, List.length_map] at hl
        obtain ⟨pq, hpq⟩ := List.exists_mem_of_length_pos (show 0 <
          (R.hitsL R.pairsL (F.outs.getD o default).key).length by omega)
        obtain ⟨hm, he⟩ := List.mem_filter.1 hpq
        exact ⟨pq, hm, by simpa [BRecord.pkey] using he⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨pq, hpq, rfl⟩)
      · obtain ⟨hl, hrow⟩ := H.rows r hr
        refine ⟨lk (R.row r), List.mem_range.2 hl, ?_⟩
        have := (H.outs _ hl).2.1 (by rw [hrow]; exact hr)
        rw [hrow] at this
        exact this.symm
      · obtain ⟨hl, hk⟩ := H.pairs pq hpq
        exact ⟨_, List.mem_range.2 hl, hk⟩

end FrameFacts

/-! ### The sums and the verdict -/

theorem foldl_zipWith {α : Type*} (f : α → List ℕ) (hf : ∀ x, (f x).length = 13) :
    ∀ (os : List α) (acc : List ℕ), acc.length = 13 → ∀ j < 13,
      (os.foldl (fun acc o => List.zipWith (· + ·) acc (f o)) acc).getD j 0 =
        acc.getD j 0 + (os.map fun o => (f o).getD j 0).sum := by
  intro os
  induction os with
  | nil => intro acc _ j _; simp
  | cons x os ih =>
    intro acc hacc j hj
    rw [List.foldl_cons, ih _ (by rw [List.length_zipWith, hacc, hf]; rfl) j hj, List.map_cons,
      List.sum_cons, List.getD_eq_getElem _ _ (by rw [List.length_zipWith, hacc, hf]; omega),
      List.getElem_zipWith, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by rw [hf]; omega)]
    ring

theorem outU_length (h σ : ℚ) (l : Z3) (sl : List (List (ℤ × ℤ × ℤ))) : (outU h σ l sl).length = 13 := by
  simp [outU]

theorem outU_getD (h σ : ℚ) (l : Z3) (sl : List (List (ℤ × ℤ × ℤ))) {j : ℕ} (hj : j < 13) :
    (outU h σ l sl).getD j 0 = ((sl.getD j []).map fun x => slotUF (slotK h σ (nn l).toNat) x ^ 2).sum := by
  rw [List.getD_eq_getElem?_getD, outU, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem sum_map_le {α : Type*} {f g : α → ℕ} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (sum_map_le fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The fast sums bound the reference sums. -/
theorem jSum_le {R : BRecord} {F : Frame} {lk : Z3 → ℕ} (H : FrameFacts R F lk) (c : ℕ) {j : ℕ}
    (hj : j < 13) : R.jSum (sigmaQ R.e R.d) (R.table c) j ≤ (cellAcc F c).getD j 0 := by
  obtain ⟨-, -, hh, hσ⟩ := R.pre_facts H.pre
  unfold cellAcc
  rw [H.record, ← Array.foldl_toList, foldl_zipWith _ (fun o => outU_length _ _ _ _) _ _
    (by simp) j hj, toList_map_range]
  rw [show (List.replicate 13 0).getD j 0 = 0 by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]; rfl, zero_add]
  unfold BRecord.jSum BRecord.table
  rw [List.map_map, ← (H.keys_perm.map _).sum_eq, List.map_map]
  refine sum_map_le fun o ho => ?_
  have ho := List.mem_range.1 ho
  simp only [Function.comp_apply]
  rw [outU_getD _ _ _ _ hj, H.slots_fast_eq ho c]
  refine sum_map_le fun x _ => Nat.pow_le_pow_left ?_ 2
  exact slotU_le_slotUF hh hσ (H.outs o ho).1 x

/-- The fast checker refines the reference checker, for every record. -/
theorem checkCellFast_sound {R : BRecord} {F : Frame} (hF : buildFrame R = some F) {c : ℕ}
    (h : checkCellFast F c = true) : R.checkCellRef c = true := by
  obtain ⟨lk, H⟩ := frame_facts hF
  unfold checkCellFast at h
  split_ifs at h with hc
  have hle := fun j (hj : j < 13) => jSum_le H c hj
  rw [H.record] at h
  unfold cellVerdict at h
  unfold BRecord.checkCellRef
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨h1, h2⟩, h3⟩, fun j hj => le_trans ?_ (h4 j hj)⟩
  have hq : ((R.jSum (sigmaQ R.e R.d) (R.table c) j : ℕ) : ℚ) ≤ (((cellAcc F c).getD j 0 : ℕ) : ℚ) := by
    exact_mod_cast hle j hj
  have hv : (0 : ℚ) ≤ 2 * problem.vol * (sigmaQ R.e R.d * sigmaQ R.e R.d) := by
    have : (0 : ℚ) ≤ problem.vol := by simp [problem]
    have := mul_self_nonneg (sigmaQ R.e R.d)
    positivity
  exact mul_le_mul_of_nonneg_left hq hv

/-- Acceptance by the fast checker gives the defect specification. -/
theorem checkCellFast_spec {R : BRecord} {F : Frame} (hF : buildFrame R = some F) {c : ℕ}
    (h : checkCellFast F c = true) : R.DefectSpec c :=
  R.checkCellRef_sound (checkCellFast_sound hF h)

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkCellFast_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkCellFast_sound

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkCellFast_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkCellFast_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.FrameFacts.slots_fast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.FrameFacts.slots_fast_eq

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.frame_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.frame_facts

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.FrameFacts.keys_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.FrameFacts.keys_perm

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.slotU_le_slotUF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.slotU_le_slotUF

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.jSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.jSum_le
