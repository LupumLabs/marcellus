import Max.Frontiers.CertificateReplayAdmission
import Max.Frontiers.CertificateReplayDenseMargin

/-! Exact execution of the captured dense replay, including its arithmetic. -/

namespace Max.CertificateReplayDense

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxCertificateReplaySource.certificate_replay
open Max.CertificateReplayArithmetic
open Max.CertificateReplayAdmission

set_option autoImplicit false

private theorem small_usize : (2 ^ 12 : Nat) ≤ Usize.max := by
  exact square_fits (width := 64) (by decide)

private theorem cell_lt {n i j : Nat} (hi : i < n) (hj : j < n) : i * n + j < n * n := by
  calc
    i * n + j < (i + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ n * n := Nat.mul_le_mul_right _ (by omega)

private theorem cell_bound {n : Usize} (small : n.val ≤ 64) :
    n.val * n.val ≤ Usize.max :=
  square_fits small

private theorem row_index (n i : Usize) (small : n.val ≤ 64) (hi : i.val < n.val) :
    ∃ base : Usize, i * n = ok base ∧ base.val = i.val * n.val := by
  apply spec_imp_exists
  apply Usize.mul_spec
  exact (Nat.mul_le_mul_right _ hi.le).trans (cell_bound small)

private theorem read_cell (n : Usize) (xs : Slice I32) (shape : square n.val xs)
    (small : n.val ≤ 64) (i j : Usize) (hi : i.val < n.val) (hj : j.val < n.val) :
    ∃ base address : Usize, ∃ x : I32, i * n = ok base ∧ base + j = ok address ∧
      xs.index_usize address = ok x ∧ x.val = entry n.val xs i.val j.val := by
  obtain ⟨base, ran, baseVal⟩ := row_index n i small hi
  have bound := cell_lt hi hj
  obtain ⟨address, add, addressVal⟩ := spec_imp_exists
    (Usize.add_spec (x := base) (y := j) (by
      rw [baseVal]
      exact bound.le.trans (cell_bound small)))
  have inside : address.val < xs.length := by rwa [addressVal, baseVal, shape]
  refine ⟨base, address, xs.val[address.val], ran, add, ?_, ?_⟩
  · simp [Slice.index_usize, inside]
  · simp [entry, word, ← baseVal, ← addressVal, List.getElem?_eq_getElem inside]

private theorem row_ok (n i : Usize) (xs : Slice I32) (small : n.val ≤ 64) (hi : i.val < n.val) :
    ∃ base : Usize, row xs n i = ok {words := xs, start := base, stride := 1#usize} ∧
      base.val = i.val * n.val := by
  obtain ⟨base, ran, value⟩ := row_index n i small hi
  exact ⟨base, by simp [row, ran], value⟩

private def columnSpan (n : Usize) (xs : Slice I32) (j : Usize) : Span :=
  ⟨xs, j, n⟩

private def rowSpan (xs : Slice I32) (start : Usize) : Span := ⟨xs, start, 1#usize⟩

private theorem row_bound (n i base : Usize) (xs : Slice I32) (shape : square n.val xs)
    (hi : i.val < n.val) (baseVal : base.val = i.val * n.val) :
    SpanInBounds (rowSpan xs base) n.val := by
  intro k hk
  change xs.length = n.val * n.val at shape
  simpa [rowSpan, baseVal, ← shape] using cell_lt hi hk

private theorem column_bound (n j : Usize) (xs : Slice I32) (shape : square n.val xs)
    (hj : j.val < n.val) : SpanInBounds (columnSpan n xs j) n.val := by
  intro k hk
  change xs.length = n.val * n.val at shape
  simpa [columnSpan, ← shape, Nat.add_comm] using cell_lt hk hj

private theorem product_dot (n i j base : Usize) (a b : Slice I32)
    (small : n.val ≤ 64) (sa : square n.val a) (sb : square n.val b)
    (hi : i.val < n.val) (hj : j.val < n.val) (baseVal : base.val = i.val * n.val) :
    ∃ out : I128, dot (rowSpan a base) (columnSpan n b j) none n = ok out ∧
      out.val = product n.val a b i.val j.val ∧ out.val.natAbs ≤ 2 ^ 68 := by
  simpa [dotBound, product, dotTerm, rowSpan, columnSpan, spanValue, entry, word,
    weightAt, baseVal, Nat.add_comm] using
    dot_spec (rowSpan a base) (columnSpan n b j) none n small
      (row_bound n i base a sa hi baseVal) (column_bound n j b sb hj) trivial

private theorem pairing_dot (n i j : Usize) (a b : Slice I32)
    (small : n.val ≤ 64) (sa : square n.val a) (sb : square n.val b)
    (hi : i.val < n.val) (hj : j.val < n.val) :
    ∃ out : I128, dot (columnSpan n a i) (columnSpan n b j) none n = ok out ∧
      out.val = pairing n.val a b i.val j.val ∧ out.val.natAbs ≤ 2 ^ 68 := by
  simpa [dotBound, pairing, dotTerm, columnSpan, spanValue, entry, word, weightAt, Nat.add_comm] using
    dot_spec (columnSpan n a i) (columnSpan n b j) none n small
      (column_bound n i a sa hi) (column_bound n j b sb hj) trivial

private theorem gram_dot (n i j : Usize) (g : Gram) (small : n.val ≤ 64)
    (sg : gramShape n.val g) (hi : i.val < n.val) (hj : j.val < n.val) :
    ∃ out : I128, gram_entry g n i j = ok out ∧ out.val = gram n.val g i.val j.val ∧
      out.val.natAbs ≤ 2 ^ 100 := by
  simpa [gram_entry, column, dotBound, gram, dotTerm, columnSpan, spanValue, entry, word,
    weightAt, weight, Nat.add_comm] using
    dot_spec (columnSpan n g.factor i) (columnSpan n g.factor j) (some g.weights) n small
      (column_bound n i g.factor sg.1 hi) (column_bound n j g.factor sg.1 hj) (by
        change n.val ≤ g.weights.length
        exact sg.2.ge)

private theorem mul_exact (x y : I128) {a b : Nat} (hx : x.val.natAbs ≤ a)
    (hy : y.val.natAbs ≤ b) (budget : a * b ≤ 2 ^ 102) :
    ∃ z : I128, x * y = ok z ∧ z.val = x.val * y.val ∧ z.val.natAbs ≤ a * b := by
  have small : (x.val * y.val).natAbs ≤ a * b := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx hy
  have fits := fits_i128 _ (small.trans budget)
  obtain ⟨z, ran, val⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨z, ran, val, val ▸ small⟩

private theorem add_exact (x y : I128) {a b : Nat} (hx : x.val.natAbs ≤ a)
    (hy : y.val.natAbs ≤ b) (budget : a + b ≤ 2 ^ 102) :
    ∃ z : I128, x + y = ok z ∧ z.val = x.val + y.val := by
  have small := (Int.natAbs_add_le x.val y.val).trans (Nat.add_le_add hx hy)
  have fits := fits_i128 _ (small.trans budget)
  exact spec_imp_exists (I128.add_spec fits.1 fits.2)

private theorem sub_exact (x y : I128) {a b : Nat} (hx : x.val.natAbs ≤ a)
    (hy : y.val.natAbs ≤ b) (budget : a + b ≤ 2 ^ 102) :
    ∃ z : I128, x - y = ok z ∧ z.val = x.val - y.val ∧ z.val.natAbs ≤ a + b := by
  have small := (Int.natAbs_sub_le x.val y.val).trans (Nat.add_le_add hx hy)
  have fits := fits_i128 _ (small.trans budget)
  obtain ⟨z, ran, val⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
  exact ⟨z, ran, val, val ▸ small⟩

private theorem widened (x : I32) : (IScalar.cast .I128 x).val.natAbs ≤ 2 ^ 31 := by
  simpa only [widen_i32] using i32_abs x

private theorem widened_unsigned (x : U32) : (UScalar.hcast .I128 x).val.natAbs ≤ 2 ^ 32 := by
  simpa only [widen_u32, Int.natAbs_natCast] using u32_abs x

private theorem increment (n i : Usize) (small : n.val ≤ 64) (inside : i.val < n.val) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  have fit := small_usize
  change i.val + 1 ≤ Usize.max
  omega

private theorem scan {S : Type} (n : Usize) (body : S → Result (ControlFlow S Bool))
    (state : Usize → S) (p : Nat → Prop)
    (stop : ∀ i : Usize, n.val ≤ i.val → body (state i) = ok (done true))
    (step : ∀ i : Usize, i.val < n.val →
      (¬ p i.val → body (state i) = ok (done false)) ∧
      (p i.val → ∃ next : Usize, next.val = i.val + 1 ∧ body (state i) = ok (cont (state next))))
    (i : Usize) :
    ∃ b, loop body (state i) = ok b ∧ (b = true ↔ ∀ k, i.val ≤ k → k < n.val → p k) := by
  rw [loop.eq_1]
  by_cases inside : i.val < n.val
  · by_cases good : p i.val
    · obtain ⟨next, nextVal, run⟩ := (step i inside).2 good
      obtain ⟨b, rest, iffRest⟩ := scan n body state p stop step next
      refine ⟨b, by simpa [run] using rest, iffRest.trans ⟨?_, ?_⟩⟩
      · intro passed k lower upper
        by_cases here : k = i.val
        · exact here ▸ good
        · exact passed k (by omega) upper
      · intro passed k lower upper
        exact passed k (by omega) upper
    · refine ⟨false, by simp [(step i inside).1 good], ?_⟩
      exact ⟨by simp, fun h => (good (h _ le_rfl inside)).elim⟩
  · exact ⟨true, by simp [stop i (by omega)], by
      exact ⟨fun _ k lower upper => by omega, fun _ => rfl⟩⟩
termination_by n.val - i.val
decreasing_by omega

private theorem diagonal_value (i j : Usize) (value : I128) :
    (if i = j then value else 0#i128).val = (if i.val = j.val then value.val else 0) := by
  by_cases h : i = j
  · simp [h]
  · have different : i.val ≠ j.val := fun same => h ((UScalar.eq_equiv _ _).mpr same)
    simp [h, different]

private theorem diagonal_run (i j : Usize) (value : I128) :
    diagonal_entry i j value = ok (if i = j then value else 0#i128) := by
  by_cases h : i = j <;> simp [diagonal_entry, h]

private theorem squared_identity (i j : Usize) (s : I128)
    (hs : s.val.natAbs ≤ 2 ^ 32) :
    ∃ q z : I128, s * s = ok q ∧ diagonal_entry i j q = ok z ∧
      z.val = (if i.val = j.val then s.val * s.val else 0) := by
  obtain ⟨q, mul, value, _⟩ := mul_exact s s hs hs (by decide)
  exact ⟨q, _, mul, diagonal_run i j q, by simp only [diagonal_value, value]⟩

private theorem product_row_spec (n size : Usize) (s : I128) (a b c : Slice I32)
    (defect : Bool) (i : Usize) (small : n.val ≤ 64) (hs : s.val.natAbs ≤ 2 ^ 32)
    (sa : square n.val a) (sb : square n.val b) (sc : square n.val c) (hi : i.val < n.val) :
    ∃ answer, product_row_matches ⟨n, size, s⟩ a b c defect i = ok answer ∧
      (answer = true ↔ ∀ j < n.val, productEntry n.val s.val a b c defect i.val j) := by
  classical
  obtain ⟨base, runRow, baseVal⟩ := row_ok n i a small hi
  let body := fun (state : Bool × Usize) =>
    product_row_matches_loop.body n s b c i a base 1#usize state.1 state.2
  let pass := productEntry n.val s.val a b c defect i.val
  have body_step (j : Usize) (hj : j.val < n.val) :
      ∃ next : Usize, next.val = j.val + 1 ∧
        body (defect, j) =
          if pass j.val then ok (cont (defect, next)) else ok (done false) := by
    obtain ⟨p, prodRun, prodVal, prodBound⟩ := product_dot n i j base a b small sa sb hi hj baseVal
    obtain ⟨offset, address, x, offsetRun, addressRun, readRun, readVal⟩ :=
      read_cell n c sc small i j hi hj
    obtain ⟨scaled, scaleRun, scaleVal, scaleBound⟩ :=
      mul_exact (IScalar.cast .I128 x) s (widened x) hs (by decide)
    obtain ⟨sum, sumRun, sumVal⟩ := add_exact p scaled prodBound scaleBound (by decide)
    obtain ⟨_, id, sqRun, idRun, idVal⟩ := squared_identity i j s hs
    obtain ⟨next, inc, nextVal⟩ := increment n j small hj
    have nondefect_eq : p = scaled ↔
        product n.val a b i.val j.val = entry n.val c i.val j.val * s.val := by
      rw [IScalar.eq_equiv, prodVal, scaleVal, widen_i32, readVal]
    have defect_eq : sum = id ↔
        product n.val a b i.val j.val + entry n.val c i.val j.val * s.val =
          (if i.val = j.val then s.val * s.val else 0) := by
      rw [IScalar.eq_equiv, sumVal, prodVal, scaleVal, widen_i32, readVal, idVal]
    have prodRun' : dot {words := a, start := base, stride := 1#usize}
        {words := b, start := j, stride := n} none n = ok p := prodRun
    refine ⟨next, nextVal, ?_⟩
    cases defect <;> simp only [body, pass, productEntry, product_row_matches_loop.body,
      UScalar.lt_equiv, hj, if_true, column, bind_tc_ok, prodRun',
      offsetRun, addressRun, readRun, lift, scaleRun, sumRun, sqRun, idRun, bne_iff_ne, ne_eq,
      nondefect_eq, defect_eq, inc, Bool.false_eq_true, if_false, ite_not]
  obtain ⟨answer, run, channels⟩ := scan n body (fun j => (defect, j)) pass
    (fun j hj => by simp [body, product_row_matches_loop.body, UScalar.lt_equiv, not_lt.mpr hj])
    (fun j hj => by
      obtain ⟨next, nextVal, branch⟩ := body_step j hj
      exact ⟨fun bad => by simp [branch, bad], fun good => ⟨next, nextVal, by simp [branch, good]⟩⟩)
    0#usize
  exact ⟨answer, by simpa [product_row_matches, runRow, product_row_matches_loop, body] using run,
    by simpa [pass] using channels⟩

private theorem mass_row_spec (n size : Usize) (s : I128) (mass : Slice I32)
    (floor : U32) (g : Gram) (i : Usize) (small : n.val ≤ 64) (hs : s.val.natAbs ≤ 2 ^ 32)
    (sm : square n.val mass) (sg : gramShape n.val g) (hi : i.val < n.val) :
    ∃ b, mass_row_matches ⟨n, size, s⟩ mass floor g i = ok b ∧
      (b = true ↔ ∀ j < n.val, massEntry n.val s.val mass floor.val g i.val j) := by
  classical
  let body := mass_row_matches_loop.body n s mass floor g.factor g.weights i
  let pass := massEntry n.val s.val mass floor.val g i.val
  have body_step (j : Usize) (hj : j.val < n.val) :
      ∃ next : Usize, next.val = j.val + 1 ∧
        body j = if pass j.val then ok (cont next) else ok (done false) := by
    obtain ⟨offset, address, x, offsetRun, addressRun, readRun, readVal⟩ :=
      read_cell n mass sm small i j hi hj
    obtain ⟨gCell, gramRun, gramVal, _⟩ := gram_dot n i j g small sg hi hj
    let δ := if i = j then UScalar.hcast .I128 floor else 0#i128
    have δRun : diagonal_entry i j (UScalar.hcast .I128 floor) = ok δ :=
      diagonal_run i j (UScalar.hcast .I128 floor)
    have δVal : δ.val = if i.val = j.val then (floor.val : Int) else 0 := by
      simp only [δ, diagonal_value, widen_u32]
    have δBound : δ.val.natAbs ≤ 2 ^ 32 := by
      rw [δVal]
      split
      · simpa only [Int.natAbs_natCast] using u32_abs floor
      · decide
    obtain ⟨rest, subRun, subVal, subBound⟩ :=
      sub_exact (IScalar.cast .I128 x) δ (widened x) δBound (by decide)
    obtain ⟨scaled, firstRun, firstVal, firstBound⟩ := mul_exact rest s subBound hs (by decide)
    obtain ⟨expected, secondRun, secondVal, _⟩ := mul_exact scaled s firstBound hs (by decide)
    obtain ⟨next, inc, nextVal⟩ := increment n j small hj
    have compare : gCell = expected ↔ pass j.val := by
      rw [IScalar.eq_equiv, gramVal, secondVal, firstVal, subVal, widen_i32, readVal, δVal]
      rfl
    cases g
    refine ⟨next, nextVal, ?_⟩
    simp only [body, mass_row_matches_loop.body, UScalar.lt_equiv, hj, if_true, offsetRun,
      addressRun, readRun, lift, bind_tc_ok, δRun, gramRun, subRun, firstRun, secondRun,
      bne_iff_ne, ne_eq, compare, inc, ite_not]
  obtain ⟨b, run, iffPass⟩ := scan n body id pass
    (fun j hj => by simp [body, mass_row_matches_loop.body, UScalar.lt_equiv, not_lt.mpr hj])
    (fun j hj => by
      obtain ⟨next, nextVal, branch⟩ := body_step j hj
      exact ⟨fun bad => by simpa [bad] using branch,
        fun good => ⟨next, nextVal, by simpa [good] using branch⟩⟩)
    0#usize
  exact ⟨b, by simpa [mass_row_matches_loop, body, id] using run,
    by simpa [pass] using iffPass⟩

private theorem norm_row_spec (n size : Usize) (s : I128) (mass : Slice I32)
    (v : Norm) (i : Usize) (small : n.val ≤ 64) (hs : s.val.natAbs ≤ 2 ^ 32)
    (sm : square n.val mass) (sv : normShape n.val v) (hi : i.val < n.val) :
    ∃ b, norm_row_matches ⟨n, size, s⟩ mass v i = ok b ∧
      (b = true ↔ ∀ j < n.val, normEntry n.val s.val mass v i.val j) := by
  classical
  let limit := UScalar.hcast .I128 v.limit
  let body := norm_row_matches_loop.body n s mass v.map v.mass_image v.slack.factor
    v.slack.weights i limit
  let pass := normEntry n.val s.val mass v i.val
  have body_step (j : Usize) (hj : j.val < n.val) :
      ∃ next : Usize, next.val = j.val + 1 ∧
        body j = if pass j.val then ok (cont next) else ok (done false) := by
    obtain ⟨offset, address, x, offsetRun, addressRun, readRun, readVal⟩ :=
      read_cell n mass sm small i j hi hj
    obtain ⟨p, pairRun, pairVal, pairBound⟩ := pairing_dot n i j v.map v.mass_image
      small sv.1 sv.2.1 hi hj
    obtain ⟨gCell, gramRun, gramVal, _⟩ := gram_dot n i j v.slack small sv.2.2 hi hj
    have limitBound : limit.val.natAbs ≤ 2 ^ 32 := widened_unsigned v.limit
    obtain ⟨q, sqRun, sqVal, sqBound⟩ := mul_exact limit limit limitBound limitBound (by decide)
    obtain ⟨scaledMass, massRun, massVal, massBound⟩ :=
      mul_exact q (IScalar.cast .I128 x) sqBound (widened x) (by decide)
    obtain ⟨scaledPairing, scaledRun, scaledVal, scaledBound⟩ :=
      mul_exact s p hs pairBound (by decide)
    obtain ⟨expected, restRun, restVal, _⟩ :=
      sub_exact scaledMass scaledPairing massBound scaledBound (by decide)
    obtain ⟨next, inc, nextVal⟩ := increment n j small hj
    have compare : gCell = expected ↔ pass j.val := by
      rw [IScalar.eq_equiv, gramVal, restVal, massVal, scaledVal, sqVal, widen_i32, readVal, pairVal]
      simp only [limit, widen_u32, pass, normEntry]
    have pairRun' : dot {words := v.map, start := i, stride := n}
        {words := v.mass_image, start := j, stride := n} none n = ok p := pairRun
    cases v
    rename_i map image slack limitWord
    cases slack
    refine ⟨next, nextVal, ?_⟩
    simp only [body, norm_row_matches_loop.body, UScalar.lt_equiv, hj, if_true, offsetRun,
      addressRun, readRun, column, lift, bind_tc_ok, pairRun', gramRun, sqRun, massRun,
      scaledRun, restRun, bne_iff_ne, ne_eq, compare, inc, ite_not]
  obtain ⟨b, run, iffPass⟩ := scan n body id pass
    (fun j hj => by simp [body, norm_row_matches_loop.body, UScalar.lt_equiv, not_lt.mpr hj])
    (fun j hj => by
      obtain ⟨next, nextVal, branch⟩ := body_step j hj
      exact ⟨fun bad => by simpa [bad] using branch,
        fun good => ⟨next, nextVal, by simpa [good] using branch⟩⟩)
    0#usize
  exact ⟨b, by simpa [norm_row_matches, norm_row_matches_loop, body, limit, id, lift] using run,
    by simpa [pass] using iffPass⟩

private theorem matrix_scan (n : Usize) (small : n.val ≤ 64)
    (body : Usize → Result (ControlFlow Usize Bool)) (rowCheck : Usize → Result Bool)
    (p : Nat → Nat → Prop)
    (bodyEq : ∀ i, body i = if i < n then
      (do let passed ← rowCheck i
          if passed then
            let next ← i + 1#usize
            ok (cont next)
          else ok (done false))
      else ok (done true))
    (rowSpec : ∀ i : Usize, i.val < n.val →
      ∃ b, rowCheck i = ok b ∧ (b = true ↔ ∀ j < n.val, p i.val j)) :
    ∃ b, loop body 0#usize = ok b ∧ (b = true ↔ entries n.val p) := by
  obtain ⟨b, run, iffPass⟩ := scan n body id (fun i => ∀ j < n.val, p i j)
    (fun i hi => by simp [bodyEq, UScalar.lt_equiv, not_lt.mpr hi])
    (fun i hi => by
      obtain ⟨passed, rowRun, iffRow⟩ := rowSpec i hi
      obtain ⟨next, inc, nextVal⟩ := increment n i small hi
      refine ⟨?_, ?_⟩
      · intro bad
        have rejected : passed = false := by
          cases passed with
          | false => rfl
          | true => exact (bad (iffRow.mp rfl)).elim
        simp [bodyEq, UScalar.lt_equiv, hi, rowRun, rejected]
      · intro good
        have accepted := iffRow.mpr good
        exact ⟨next, nextVal, by simp [bodyEq, UScalar.lt_equiv, hi, rowRun, accepted, inc]⟩)
    0#usize
  exact ⟨b, run, by simpa [entries] using iffPass⟩

private theorem product_spec (p : Profile) (a b c : Slice I32) (defect : Bool)
    (small : p.width.val ≤ 64) (scale : p.scale.val.natAbs ≤ 2 ^ 32)
    (sa : square p.width.val a) (sb : square p.width.val b) (sc : square p.width.val c) :
    ∃ r, product_matches p a b c defect = ok r ∧
      (r = true ↔ entries p.width.val (productEntry p.width.val p.scale.val a b c defect)) := by
  obtain ⟨r, run, iffPass⟩ :=
    matrix_scan p.width small (product_matches_loop.body p a b c defect)
      (product_row_matches p a b c defect) _ (fun _ => rfl)
      (fun i hi => product_row_spec p.width p.square p.scale a b c defect i small scale sa sb sc hi)
  exact ⟨r, run, iffPass⟩

private theorem mass_spec (p : Profile) (mass : Slice I32) (floor : U32) (g : Gram)
    (small : p.width.val ≤ 64) (scale : p.scale.val.natAbs ≤ 2 ^ 32)
    (sm : square p.width.val mass) (sg : gramShape p.width.val g) :
    ∃ r, mass_matches p mass floor g = ok r ∧
      (r = true ↔ entries p.width.val (massEntry p.width.val p.scale.val mass floor.val g)) := by
  cases g
  obtain ⟨r, run, iffPass⟩ :=
    matrix_scan p.width small (mass_matches_loop.body p mass floor _ _)
      (mass_row_matches p mass floor _) _ (fun _ => rfl)
      (fun i hi => mass_row_spec p.width p.square p.scale mass floor _ i small scale sm sg hi)
  exact ⟨r, run, iffPass⟩

private theorem norm_spec (p : Profile) (mass : Slice I32) (v : Norm)
    (small : p.width.val ≤ 64) (scale : p.scale.val.natAbs ≤ 2 ^ 32)
    (sm : square p.width.val mass) (sv : normShape p.width.val v) :
    ∃ r, norm_matches p mass v = ok r ∧
      (r = true ↔ entries p.width.val (normEntry p.width.val p.scale.val mass v)) := by
  cases v
  rename_i map image slack limit
  cases slack
  obtain ⟨r, run, iffPass⟩ :=
    matrix_scan p.width small (norm_matches_loop.body p mass _ _ _ _ limit)
      (norm_row_matches p mass _) _ (fun _ => rfl)
      (fun i hi => norm_row_spec p.width p.square p.scale mass _ i small scale sm sv hi)
  exact ⟨r, run, iffPass⟩

private theorem gram_shape_spec (p : Profile) (g : Gram)
    (size : p.square.val = p.width.val * p.width.val) :
    ∃ b, gram_shape p g = ok b ∧ (b = true ↔ gramShape p.width.val g) := by
  by_cases factor : g.factor.length = p.width.val * p.width.val
  · by_cases weights : g.weights.length = p.width.val
    · exact ⟨true, by simp [gram_shape, UScalar.eq_equiv, size, factor, weights],
        by simp [gramShape, square, factor, weights]⟩
    · exact ⟨false, by simp [gram_shape, UScalar.eq_equiv, size, factor, weights],
        by simp [gramShape, square, weights]⟩
  · exact ⟨false, by simp [gram_shape, size, factor],
      by simp [gramShape, square, factor]⟩

private theorem norm_shape_spec (p : Profile) (v : Norm)
    (size : p.square.val = p.width.val * p.width.val) :
    ∃ b, norm_shape p v = ok b ∧ (b = true ↔ normShape p.width.val v) := by
  by_cases map : v.map.length = p.width.val * p.width.val
  · by_cases image : v.mass_image.length = p.width.val * p.width.val
    · obtain ⟨b, run, pass⟩ := gram_shape_spec p v.slack size
      exact ⟨b, by simp [norm_shape, UScalar.eq_equiv, size, map, image, run],
        by simpa [normShape, square, map, image] using pass⟩
    · exact ⟨false, by simp [norm_shape, UScalar.eq_equiv, size, map, image],
        by simp [normShape, square, image]⟩
  · exact ⟨false, by simp [norm_shape, size, map],
      by simp [normShape, square, map]⟩

private theorem equations_iff (n : Nat) (s : Int) (operator mass : Slice I32) (w : InverseDefect) :
    WitnessEquations n s operator mass w ↔
      0 < w.mass_floor.val ∧ (w.defect.limit.val : Int) < s ∧ 0 < w.inverse.limit.val ∧
      0 < w.margin.val ∧ (w.margin.val : Int) * w.inverse.limit.val ≤ (s - w.defect.limit.val) * s ∧
      entries n (massEntry n s mass w.mass_floor.val w.mass_slack) ∧
      entries n (productEntry n s w.preconditioner operator w.defect.map true) ∧
      entries n (productEntry n s w.preconditioner mass w.inverse.map false) ∧
      entries n (productEntry n s mass w.defect.map w.defect.mass_image false) ∧
      entries n (productEntry n s mass w.inverse.map w.inverse.mass_image false) ∧
      entries n (normEntry n s mass w.defect) ∧ entries n (normEntry n s mass w.inverse) := by
  constructor
  · rintro ⟨floor, η, γ, β, threshold, m, e, p, me, mp, en, pn⟩
    exact ⟨floor, η, γ, β, threshold, m, e, p, me, mp, en, pn⟩
  · rintro ⟨floor, η, γ, β, threshold, m, e, p, me, mp, en, pn⟩
    exact ⟨floor, η, γ, β, threshold, m, e, p, me, mp, en, pn⟩

/-- The dense verdict is exact on every input, including the admission and shape refusals. -/
noncomputable def inverseVerdict (n : Nat) (s : U32) (operator mass : Slice I32) (w : InverseDefect) :
    core.result.Result Unit ReplayError := by
  classical
  exact if n = 0 ∨ 64 < n then .Err .Width
    else if s.val = 0 then .Err .InvalidWitness
    else if ¬ inverseShape n operator mass w then .Err .Shape
    else if WitnessEquations n (s.val : Int) operator mass w then .Ok ()
    else .Err .InvalidWitness

private theorem unsigned_zero (x : U32) : x.val = (0#u32 : U32).val ↔ ¬ 0 < x.val := by
  change x.val = 0 ↔ ¬ 0 < x.val
  omega

set_option maxHeartbeats 1000000 in
theorem check_inverse_defect_spec (width : Usize) (denominator : U32) (operator mass : Slice I32)
    (w : InverseDefect) :
    check_inverse_defect width denominator operator mass w =
      ok (inverseVerdict width.val denominator operator mass w) := by
  classical
  by_cases widthBad : width.val = 0 ∨ 64 < width.val
  · simp [check_inverse_defect, inverseVerdict, widthBad, admit_width_refused width denominator widthBad]
  have positive : 0 < width.val := by omega
  have small : width.val ≤ 64 := by omega
  by_cases scaleZero : denominator.val = 0
  · simp [check_inverse_defect, inverseVerdict, widthBad, scaleZero,
      admit_denominator_refused width denominator positive small scaleZero]
  have scalePositive : 0 < denominator.val := by omega
  obtain ⟨p, admitted, sameWidth, size, exactScale⟩ :=
    admit_spec width denominator positive small scalePositive
  have bounds : p.scale.val.natAbs ≤ 2 ^ 32 := by
    rw [exactScale, Int.natAbs_natCast]
    exact u32_abs denominator
  obtain ⟨gm, gramShapeRun, gramShapeEq⟩ := gram_shape_spec p w.mass_slack (sameWidth ▸ size)
  obtain ⟨de, defectShapeRun, defectShapeEq⟩ := norm_shape_spec p w.defect (sameWidth ▸ size)
  obtain ⟨pi, inverseShapeRun, inverseShapeEq⟩ := norm_shape_spec p w.inverse (sameWidth ▸ size)
  rw [sameWidth] at gramShapeEq defectShapeEq inverseShapeEq
  rw [check_inverse_defect, admitted, bind_tc_ok]
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, size, ite_not,
    gramShapeRun, defectShapeRun, inverseShapeRun, bind_tc_ok, gramShapeEq, defectShapeEq,
    inverseShapeEq, inverseVerdict, widthBad, scaleZero, if_false]
  by_cases sa : operator.length = width.val * width.val
  · by_cases sm : mass.length = width.val * width.val
    · by_cases sr : w.preconditioner.length = width.val * width.val
      · by_cases sg : gramShape width.val w.mass_slack
        · by_cases se : normShape width.val w.defect
          · by_cases sp : normShape width.val w.inverse
            · have shaped : inverseShape width.val operator mass w := ⟨sa, sm, sr, sg, se, sp⟩
              simp only [sa, sm, sr, sg, se, sp, shaped, if_true]
              have small' : p.width.val ≤ 64 := sameWidth.symm ▸ small
              obtain ⟨m, mRun, mEq⟩ := mass_spec p mass w.mass_floor w.mass_slack
                small' bounds (sameWidth.symm ▸ sm) (sameWidth.symm ▸ sg)
              obtain ⟨e, eRun, eEq⟩ := product_spec p w.preconditioner operator w.defect.map true
                small' bounds (sameWidth.symm ▸ sr) (sameWidth.symm ▸ sa) (sameWidth.symm ▸ se.1)
              obtain ⟨a, aRun, aEq⟩ := product_spec p w.preconditioner mass w.inverse.map false
                small' bounds (sameWidth.symm ▸ sr) (sameWidth.symm ▸ sm) (sameWidth.symm ▸ sp.1)
              obtain ⟨me, meRun, meEq⟩ := product_spec p mass w.defect.map w.defect.mass_image false
                small' bounds (sameWidth.symm ▸ sm) (sameWidth.symm ▸ se.1) (sameWidth.symm ▸ se.2.1)
              obtain ⟨ma, maRun, maEq⟩ := product_spec p mass w.inverse.map w.inverse.mass_image false
                small' bounds (sameWidth.symm ▸ sm) (sameWidth.symm ▸ sp.1) (sameWidth.symm ▸ sp.2.1)
              obtain ⟨ne, neRun, neEq⟩ := norm_spec p mass w.defect small' bounds
                (sameWidth.symm ▸ sm) (sameWidth.symm ▸ se)
              obtain ⟨na, naRun, naEq⟩ := norm_spec p mass w.inverse small' bounds
                (sameWidth.symm ▸ sm) (sameWidth.symm ▸ sp)
              obtain ⟨lhs, lhsRun, lhsVal, _⟩ := mul_exact
                (UScalar.hcast .I128 w.margin) (UScalar.hcast .I128 w.inverse.limit)
                (widened_unsigned w.margin) (widened_unsigned w.inverse.limit) (by decide)
              obtain ⟨gap, gapRun, gapVal, gapBound⟩ := sub_exact p.scale
                (UScalar.hcast .I128 w.defect.limit) bounds (widened_unsigned w.defect.limit) (by decide)
              obtain ⟨rhs, rhsRun, rhsVal, _⟩ := mul_exact gap p.scale gapBound bounds (by decide)
              rw [sameWidth, exactScale] at mEq eEq aEq meEq maEq neEq naEq
              have cmp : rhs < lhs ↔
                  ¬ (w.margin.val : Int) * w.inverse.limit.val ≤
                    ((denominator.val : Int) - w.defect.limit.val) * denominator.val := by
                rw [IScalar.lt_equiv, rhsVal, lhsVal, gapVal, exactScale, widen_u32, widen_u32, widen_u32,
                  not_le]
              have defectGuard : denominator ≤ w.defect.limit ↔
                  ¬ (w.defect.limit.val : Int) < denominator.val := by
                simp [UScalar.le_equiv]
              simp only [lift, lhsRun, gapRun, rhsRun, bind_tc_ok, cmp, ite_not,
                mRun, eRun, aRun, meRun, maRun, neRun, naRun, mEq, eEq, aEq, meEq, maEq, neEq, naEq,
                equations_iff, unsigned_zero, defectGuard, ← ite_and]
              rw [apply_ite (fun r : core.result.Result Unit ReplayError => ok r)]
            · simp [inverseShape, square, sa, sm, sr, sg, se, sp]
          · simp [inverseShape, square, sa, sm, sr, sg, se]
        · simp [inverseShape, square, sa, sm, sr, sg]
      · simp [inverseShape, square, sa, sm, sr]
    · simp [inverseShape, square, sa, sm]
  · simp [inverseShape, square, sa]

/-- Acceptance proves a positive mass and a positive lower margin for the decoded operator. -/
theorem check_inverse_defect_sound (width : Usize) (denominator : U32) (operator mass : Slice I32)
    (w : InverseDefect)
    (accepted : check_inverse_defect width denominator operator mass w = ok (.Ok ())) :
    let A := matrix width.val (denominator.val : Int) operator
    let M := matrix width.val (denominator.val : Int) mass
    let β := (w.margin.val : ℚ) / (denominator.val : ℚ)
    M.PosDef ∧ 0 < β ∧ (∀ x, ∃! y, M.mulVec y = A.mulVec x) ∧
      ∀ x y, M.mulVec y = A.mulVec x →
        β ^ 2 * MixedPairing.energy M x ≤ MixedPairing.energy M y := by
  have valid : WitnessEquations width.val (denominator.val : Int) operator mass w := by
    rw [check_inverse_defect_spec, inverseVerdict] at accepted
    split_ifs at accepted <;> first | assumption | cases accepted
  exact valid.sound

end Max.CertificateReplayDense

/-- info: 'Max.CertificateReplayDense.check_inverse_defect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayDense.check_inverse_defect_spec

/-- info: 'Max.CertificateReplayDense.check_inverse_defect_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayDense.check_inverse_defect_sound
