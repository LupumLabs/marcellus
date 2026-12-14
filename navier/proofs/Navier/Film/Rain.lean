import Navier.FilmSource.Funs

/-! Exact deterministic rain words and correspondence with the generated source. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource

namespace Navier.SourceProofs.Film.Rain

structure Admitted (pane : film.Pane) (rain : film.Rain) : Prop where
  cols_pos : 0 < pane.cols.val
  rows_pos : 0 < pane.rows.val
  attempts_le : rain.attempts.val ≤ 64
  chance_le : rain.chance_permille.val ≤ 1000
  min_pos : 0 < rain.min_volume_nl.val
  min_le_max : rain.min_volume_nl.val ≤ rain.max_volume_nl.val

/-- The fixed eight-byte `NVRAIN01` domain prefix. -/
def domainPrefix : List U8 := [78#u8, 86#u8, 82#u8, 65#u8, 73#u8, 78#u8, 48#u8, 49#u8]

def littleEndian64 (word : U64) : List U8 := word.bv.toLEBytes.map UScalar.mk

def littleEndian32 (word : U32) : List U8 := word.bv.toLEBytes.map UScalar.mk

@[simp] theorem littleEndian64_length (word : U64) : (littleEndian64 word).length = 8 := by
  simp [littleEndian64]

@[simp] theorem littleEndian32_length (word : U32) : (littleEndian32 word).length = 4 := by
  simp [littleEndian32]

/-- Eight prefix bytes, eight seed bytes, eight tick bytes, four index bytes. -/
def preimage (seed : film.Seed) (tick : film.Tick) (index : U32) : List U8 :=
  domainPrefix ++ littleEndian64 seed ++ littleEndian64 tick ++ littleEndian32 index

theorem preimage_length (seed : film.Seed) (tick : film.Tick) (index : U32) :
    (preimage seed tick index).length = 28 := by
  simp [preimage, domainPrefix, littleEndian64, littleEndian32]

theorem preimage_layout (seed : film.Seed) (tick : film.Tick) (index : U32) :
    (preimage seed tick index).take 8 = domainPrefix ∧
    ((preimage seed tick index).drop 8).take 8 = littleEndian64 seed ∧
    ((preimage seed tick index).drop 16).take 8 = littleEndian64 tick ∧
    (preimage seed tick index).drop 24 = littleEndian32 index := by
  simp [preimage, domainPrefix, List.take_append, List.drop_append]

/-- FNV-1a: xor the zero-extended byte, then multiply modulo 2^64. -/
def hashStep (word : U64) (byte : U8) : U64 :=
  ⟨(word.bv ^^^ byte.bv.setWidth 64) * 1099511628211#64⟩

def hashBytes (word : U64) (bytes : List U8) : U64 := bytes.foldl hashStep word

def initialWord (seed : film.Seed) (tick : film.Tick) (index : U32) : U64 :=
  hashBytes 14695981039346656037#u64 (preimage seed tick index)

/-- The counter increments with wrapping 64-bit addition before each draw. -/
def counter (word : U64) : U64 := ⟨word.bv + 11400714819323198485#64⟩

/-- Logical shifts, xor, and wrapping 64-bit products in the production mix. -/
def mix (word : U64) : U64 :=
  let z₁ := (word.bv ^^^ (word.bv >>> 30)) * 13787848793156543929#64
  let z₂ := (z₁ ^^^ (z₁ >>> 27)) * 10723151780598845931#64
  ⟨z₂ ^^^ (z₂ >>> 31)⟩

def draw (word : U64) : U64 := mix (counter word)

structure Draws where
  chance : U64
  x : U64
  y : U64
  volume : U64

/-- Draw order is chance, x, y, then volume. -/
def draws (seed : film.Seed) (tick : film.Tick) (index : U32) : Draws :=
  let word := initialWord seed tick index
  ⟨draw word, draw (counter word), draw (counter (counter word)),
    draw (counter (counter (counter word)))⟩

def span (rain : film.Rain) : Nat := rain.max_volume_nl.val - rain.min_volume_nl.val + 1

def candidate (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) : film.Drop :=
  let words := draws seed tick index
  ⟨⟨BitVec.ofNat 16 (words.x.val % pane.cols.val)⟩,
    ⟨BitVec.ofNat 16 (words.y.val % pane.rows.val)⟩,
    ⟨BitVec.ofNat 32 (rain.min_volume_nl.val + words.volume.val % span rain)⟩,
    tick⟩

/-- A pure word specification; it makes no probability or rainfall claim. -/
def produce (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) : Option film.Drop :=
  if index.val ≥ rain.attempts.val then none
  else if (draws seed tick index).chance.val % 1000 ≥ rain.chance_permille.val then none
  else some (candidate pane rain seed tick index)

private theorem hashStep_eq (word : U64) (byte : U8) :
    core.num.U64.wrapping_mul (word ^^^ core.convert.num.FromU64U8.from byte)
      1099511628211#u64 = hashStep word byte := by
  rfl

private theorem hash_tail (iter : core.slice.iter.Iter U8) (word : U64)
    (active : iter.i < iter.slice.val.length) :
    hashBytes word (iter.slice.val.drop iter.i) =
      hashBytes (hashStep word iter.slice[iter.i]) (iter.slice.val.drop (iter.i + 1)) := by
  rw [List.drop_eq_getElem_cons active]
  rfl

private theorem hash_body_spec (iter : core.slice.iter.Iter U8) (word : U64) :
    film.checkpoint.Hash.bytes_loop.body iter word
      ⦃ flow => match flow with
        | .cont (next, hash) =>
          next.slice = iter.slice ∧ next.i = iter.i + 1 ∧
          iter.i < iter.slice.val.length ∧
          hashBytes hash (next.slice.val.drop next.i) =
            hashBytes word (iter.slice.val.drop iter.i)
        | .done hash => hash = hashBytes word (iter.slice.val.drop iter.i) ⦄ := by
  by_cases active : iter.i < iter.slice.val.length
  · simp only [film.checkpoint.Hash.bytes_loop.body, core.slice.iter.IteratorSliceIter.next,
      Slice.len_val, Slice.length, dif_pos active, bind_tc_ok, lift, hashStep_eq]
    exact ⟨rfl, rfl, active, (hash_tail iter word active).symm⟩
  · simp only [film.checkpoint.Hash.bytes_loop.body, core.slice.iter.IteratorSliceIter.next,
      Slice.len_val, Slice.length, dif_neg active, bind_tc_ok]
    simp [hashBytes, List.drop_eq_nil_of_le (by omega : iter.slice.val.length ≤ iter.i)]

theorem hash_loop_eq (iter : core.slice.iter.Iter U8) (word : U64) :
    film.checkpoint.Hash.bytes_loop iter word =
      ok (hashBytes word (iter.slice.val.drop iter.i)) := by
  have specification : film.checkpoint.Hash.bytes_loop iter word
      ⦃ hash => hash = hashBytes word (iter.slice.val.drop iter.i) ⦄ := by
    unfold film.checkpoint.Hash.bytes_loop
    apply loop.spec_decr_nat
      (measure := fun (state : core.slice.iter.Iter U8 × U64) => state.1.slice.val.length - state.1.i)
      (inv := fun state => hashBytes state.2 (state.1.slice.val.drop state.1.i) =
        hashBytes word (iter.slice.val.drop iter.i))
      (post := fun hash => hash = hashBytes word (iter.slice.val.drop iter.i))
    · intro current invariant
      apply spec_mono (hash_body_spec current.1 current.2)
      intro flow result
      cases flow with
      | cont next =>
        obtain ⟨same, next_i, active, preserved⟩ := result
        exact ⟨preserved.trans invariant, by simp only [same, next_i]; omega⟩
      | done hash => exact result.trans invariant
    · rfl
  obtain ⟨hash, called, equal⟩ := spec_imp_exists specification
  simpa only [equal] using called

theorem hash_bytes_eq (word : U64) (bytes : Slice U8) :
    film.checkpoint.Hash.bytes word bytes = ok (hashBytes word bytes.val) := by
  simpa only [film.checkpoint.Hash.bytes,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, List.drop_zero] using hash_loop_eq ⟨bytes, 0⟩ word

theorem draw_eq (word : U64) :
    film.rain.generate.closure.Insts.CoreOpsFunctionFnMutTupleU64.call_mut word () =
      ok (draw word, counter word, fun word => word) := by
  simp only [film.rain.generate.closure.Insts.CoreOpsFunctionFnMutTupleU64.call_mut,
    lift, bind_tc_ok, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar,
    UScalar.shiftRight, IScalar.toNat, IScalar.val, UScalarTy.U64_numBits_eq,
    show (30#i32).bv.toInt = 30 from rfl,
    show (27#i32).bv.toInt = 27 from rfl,
    show (31#i32).bv.toInt = 31 from rfl]
  rfl

private theorem hashBytes_append (word : U64) (first second : List U8) :
    hashBytes word (first ++ second) = hashBytes (hashBytes word first) second := by
  simp [hashBytes, List.foldl_append]

theorem generate_eq (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (admitted : Admitted pane rain) :
    film.rain.generate pane rain seed tick index = ok (produce pane rain seed tick index) := by
  have attemptValue := core.convert.num.FromU32U8.from_val_eq rain.attempts
  by_cases cutoff : index.val ≥ rain.attempts.val
  · have test : index ≥ core.convert.num.FromU32U8.from rain.attempts := by
      change index.val ≥ _
      rw [attemptValue]
      exact cutoff
    simp only [film.rain.generate, lift, bind_tc_ok, if_pos test, produce, if_pos cutoff]
  · have test : ¬index ≥ core.convert.num.FromU32U8.from rain.attempts := by
      change ¬index.val ≥ _
      rw [attemptValue]
      exact cutoff
    simp only [film.rain.generate, lift, bind_tc_ok, if_neg test,
      film.checkpoint.Hash.new, hash_bytes_eq, film.checkpoint.Hash.finish,
      Array.val_to_slice, Array.make, core.num.U64.to_le_bytes, core.num.U32.to_le_bytes]
    simp only [← hashBytes_append]
    change (do
      let (chance, next, _) ← film.rain.generate.closure.Insts.CoreOpsFunctionFnMutTupleU64.call_mut
        (initialWord seed tick index) ()
      let chance ← chance % 1000#u64
      if chance ≥ core.convert.num.FromU64U16.from rain.chance_permille then ok none
      else do
        let (xword, next₁, _) ← film.rain.generate.closure.Insts.CoreOpsFunctionFnMutTupleU64.call_mut next ()
        let xmod ← xword % core.convert.num.FromU64U16.from pane.cols
        let (yword, next₂, _) ← film.rain.generate.closure.Insts.CoreOpsFunctionFnMutTupleU64.call_mut next₁ ()
        let ymod ← yword % core.convert.num.FromU64U16.from pane.rows
        let width ← core.convert.num.FromU64U32.from rain.max_volume_nl -
          core.convert.num.FromU64U32.from rain.min_volume_nl
        let width ← width + 1#u64
        let (vword, _, _) ← film.rain.generate.closure.Insts.CoreOpsFunctionFnMutTupleU64.call_mut next₂ ()
        let vmod ← vword % width
        let volume ← core.convert.num.FromU64U32.from rain.min_volume_nl + vmod
        ok (some ⟨UScalar.cast .U16 xmod, UScalar.cast .U16 ymod, UScalar.cast .U32 volume, tick⟩)) =
      ok (produce pane rain seed tick index)
    simp only [draw_eq, bind_tc_ok]
    let words := draws seed tick index
    change (do
      let chance ← words.chance % 1000#u64
      if chance ≥ core.convert.num.FromU64U16.from rain.chance_permille then ok none
      else do
        let xmod ← words.x % core.convert.num.FromU64U16.from pane.cols
        let ymod ← words.y % core.convert.num.FromU64U16.from pane.rows
        let width ← core.convert.num.FromU64U32.from rain.max_volume_nl -
          core.convert.num.FromU64U32.from rain.min_volume_nl
        let width ← width + 1#u64
        let vmod ← words.volume % width
        let volume ← core.convert.num.FromU64U32.from rain.min_volume_nl + vmod
        ok (some ⟨UScalar.cast .U16 xmod, UScalar.cast .U16 ymod, UScalar.cast .U32 volume, tick⟩)) =
      ok (produce pane rain seed tick index)
    obtain ⟨chance, chanceCalled, chanceValue⟩ := spec_imp_exists
      (U64.rem_spec words.chance (y := 1000#u64) (by simp))
    simp only [chanceCalled, bind_tc_ok]
    have chanceValue : chance.val = words.chance.val % 1000 := by simpa using chanceValue
    by_cases missed : words.chance.val % 1000 ≥ rain.chance_permille.val
    · have missed' : (draws seed tick index).chance.val % 1000 ≥ rain.chance_permille.val := missed
      have chanceTest : chance ≥ core.convert.num.FromU64U16.from rain.chance_permille := by
        change chance.val ≥ _
        simpa only [chanceValue, core.convert.num.FromU64U16.from_val_eq] using missed
      simp only [if_pos chanceTest, produce, if_neg cutoff, if_pos missed']
    · have missed' : ¬(draws seed tick index).chance.val % 1000 ≥ rain.chance_permille.val := missed
      have chanceTest : ¬chance ≥ core.convert.num.FromU64U16.from rain.chance_permille := by
        change ¬chance.val ≥ _
        simpa only [chanceValue, core.convert.num.FromU64U16.from_val_eq] using missed
      simp only [if_neg chanceTest, produce, if_neg cutoff, if_neg missed']
      obtain ⟨xmod, xCalled, xValue⟩ := spec_imp_exists
        (U64.rem_spec words.x (y := core.convert.num.FromU64U16.from pane.cols)
          (by simpa only [core.convert.num.FromU64U16.from_val_eq] using Nat.ne_of_gt admitted.cols_pos))
      obtain ⟨ymod, yCalled, yValue⟩ := spec_imp_exists
        (U64.rem_spec words.y (y := core.convert.num.FromU64U16.from pane.rows)
          (by simpa only [core.convert.num.FromU64U16.from_val_eq] using Nat.ne_of_gt admitted.rows_pos))
      obtain ⟨width, subCalled, widthValue⟩ := spec_imp_exists
        (U64.sub_spec (x := core.convert.num.FromU64U32.from rain.max_volume_nl)
          (y := core.convert.num.FromU64U32.from rain.min_volume_nl)
          (by simpa only [core.convert.num.FromU64U32.from_val_eq] using admitted.min_le_max))
      have widthValue : width.val = rain.max_volume_nl.val - rain.min_volume_nl.val := by
        simpa only [core.convert.num.FromU64U32.from_val_eq] using widthValue.1
      obtain ⟨width₁, addCalled, spanValue⟩ := spec_imp_exists
        (U64.add_spec (x := width) (y := 1#u64) (by
          have bounded := rain.max_volume_nl.hmax
          simp only [widthValue]
          scalar_tac))
      have spanValue : width₁.val = span rain := by simpa [span, widthValue] using spanValue
      have spanPos : 0 < width₁.val := by rw [spanValue]; unfold span; omega
      obtain ⟨vmod, vCalled, vValue⟩ := spec_imp_exists
        (U64.rem_spec words.volume (y := width₁) (Nat.ne_of_gt spanPos))
      have vBound := Nat.mod_lt words.volume.val spanPos
      have volumeBound : rain.min_volume_nl.val + vmod.val ≤ rain.max_volume_nl.val := by
        rw [← vValue] at vBound
        rw [spanValue] at vBound
        unfold span at vBound
        have ordered := admitted.min_le_max
        omega
      obtain ⟨volume, volumeCalled, volumeValue⟩ := spec_imp_exists
        (U64.add_spec (x := core.convert.num.FromU64U32.from rain.min_volume_nl) (y := vmod)
          (by have bounded := rain.max_volume_nl.hmax; scalar_tac))
      simp only [xCalled, yCalled, subCalled, addCalled, vCalled, volumeCalled, bind_tc_ok]
      apply congrArg (fun drop => ok (some drop))
      have xValue : xmod.val = words.x.val % pane.cols.val := by
        simpa only [core.convert.num.FromU64U16.from_val_eq] using xValue
      have yValue : ymod.val = words.y.val % pane.rows.val := by
        simpa only [core.convert.num.FromU64U16.from_val_eq] using yValue
      have volumeValue : volume.val = rain.min_volume_nl.val + words.volume.val % span rain := by
        simpa only [core.convert.num.FromU64U32.from_val_eq, vValue, spanValue] using volumeValue
      have xEq : UScalar.cast .U16 xmod = (candidate pane rain seed tick index).x := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, xValue]
        simp only [candidate, UScalar.val, UScalarTy.U16_numBits_eq, BitVec.toNat_ofNat]
        rfl
      have yEq : UScalar.cast .U16 ymod = (candidate pane rain seed tick index).y := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, yValue]
        simp only [candidate, UScalar.val, UScalarTy.U16_numBits_eq, BitVec.toNat_ofNat]
        rfl
      have volumeEq : UScalar.cast .U32 volume = (candidate pane rain seed tick index).volume_nl := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, volumeValue]
        simp only [candidate, UScalar.val, UScalarTy.U32_numBits_eq, BitVec.toNat_ofNat]
        rfl
      rw [xEq, yEq, volumeEq]
      rfl

theorem public_eq {N : Usize} (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (admitted : Admitted source.pane source.law.rain) :
    film.DropRegister.rain source seed tick index =
      ok (produce source.pane source.law.rain seed tick index) :=
  generate_eq source.pane source.law.rain seed tick index admitted

theorem produce_some_iff (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (drop : film.Drop) :
    produce pane rain seed tick index = some drop ↔
      index.val < rain.attempts.val ∧
      (draws seed tick index).chance.val % 1000 < rain.chance_permille.val ∧
      drop = candidate pane rain seed tick index := by
  unfold produce
  split_ifs with cutoff missed
  · simp only [false_iff]
    rintro ⟨active, _⟩
    omega
  · simp only [false_iff]
    rintro ⟨_, chance, _⟩
    omega
  · simp only [Option.some.injEq]
    constructor
    · intro equal
      exact ⟨by omega, by omega, equal.symm⟩
    · rintro ⟨_, _, equal⟩
      exact equal.symm

private theorem nat16_val (value : Nat) (bound : value < 2 ^ 16) :
    (⟨BitVec.ofNat 16 value⟩ : U16).val = value := by
  change value % 2 ^ 16 = value
  exact Nat.mod_eq_of_lt bound

private theorem nat32_val (value : Nat) (bound : value < 2 ^ 32) :
    (⟨BitVec.ofNat 32 value⟩ : U32).val = value := by
  change value % 2 ^ 32 = value
  exact Nat.mod_eq_of_lt bound

theorem candidate_fields (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (admitted : Admitted pane rain) :
    (candidate pane rain seed tick index).x.val = (draws seed tick index).x.val % pane.cols.val ∧
    (candidate pane rain seed tick index).y.val = (draws seed tick index).y.val % pane.rows.val ∧
    (candidate pane rain seed tick index).volume_nl.val =
      rain.min_volume_nl.val + (draws seed tick index).volume.val % span rain ∧
    (candidate pane rain seed tick index).born = tick := by
  have xBound := Nat.mod_lt (draws seed tick index).x.val admitted.cols_pos
  have yBound := Nat.mod_lt (draws seed tick index).y.val admitted.rows_pos
  have xFits : (draws seed tick index).x.val % pane.cols.val < 2 ^ 16 := by
    have bounded := pane.cols.hmax
    scalar_tac
  have yFits : (draws seed tick index).y.val % pane.rows.val < 2 ^ 16 := by
    have bounded := pane.rows.hmax
    scalar_tac
  have spanPos : 0 < span rain := by unfold span; omega
  have vBound := Nat.mod_lt (draws seed tick index).volume.val spanPos
  have vFits : rain.min_volume_nl.val + (draws seed tick index).volume.val % span rain < 2 ^ 32 := by
    have ordered := admitted.min_le_max
    have bounded := rain.max_volume_nl.hmax
    unfold span at vBound ⊢
    scalar_tac
  simp only [candidate]
  exact ⟨nat16_val _ xFits, nat16_val _ yFits, nat32_val _ vFits, trivial⟩

theorem produced_valid {pane : film.Pane} {rain : film.Rain} {seed : film.Seed}
    {tick : film.Tick} {index : U32} {drop : film.Drop} (admitted : Admitted pane rain)
    (produced : produce pane rain seed tick index = some drop) :
    drop.x.val < pane.cols.val ∧ drop.y.val < pane.rows.val ∧
    rain.min_volume_nl.val ≤ drop.volume_nl.val ∧
    drop.volume_nl.val ≤ rain.max_volume_nl.val ∧
    0 < drop.volume_nl.val ∧ drop.born = tick := by
  obtain ⟨_, _, equal⟩ := (produce_some_iff pane rain seed tick index drop).mp produced
  rw [equal]
  obtain ⟨xValue, yValue, volumeValue, birth⟩ := candidate_fields pane rain seed tick index admitted
  rw [xValue, yValue, volumeValue]
  have spanPos : 0 < span rain := by unfold span; omega
  have volumeBound := Nat.mod_lt (draws seed tick index).volume.val spanPos
  have ordered := admitted.min_le_max
  have positive := admitted.min_pos
  unfold span at volumeBound ⊢
  exact ⟨Nat.mod_lt _ admitted.cols_pos, Nat.mod_lt _ admitted.rows_pos,
    by omega, by omega, by omega, birth⟩

theorem generate_some_iff (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (admitted : Admitted pane rain) (drop : film.Drop) :
    film.rain.generate pane rain seed tick index = ok (some drop) ↔
      index.val < rain.attempts.val ∧
      (draws seed tick index).chance.val % 1000 < rain.chance_permille.val ∧
      drop = candidate pane rain seed tick index := by
  rw [generate_eq pane rain seed tick index admitted]
  simp only [Result.ok.injEq]
  exact produce_some_iff pane rain seed tick index drop

theorem produce_out_of_range (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (cutoff : rain.attempts.val ≤ index.val) :
    produce pane rain seed tick index = none := by
  simp only [produce, if_pos cutoff]

theorem out_of_range (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (cutoff : rain.attempts.val ≤ index.val) :
    film.rain.generate pane rain seed tick index = ok none := by
  have test : index ≥ core.convert.num.FromU32U8.from rain.attempts := by
    change index.val ≥ _
    simpa only [core.convert.num.FromU32U8.from_val_eq] using cutoff
  simp only [film.rain.generate, lift, bind_tc_ok, if_pos test]

theorem produce_chance_zero (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (zero : rain.chance_permille.val = 0) :
    produce pane rain seed tick index = none := by
  simp [produce, zero]

theorem chance_zero (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (admitted : Admitted pane rain)
    (zero : rain.chance_permille.val = 0) :
    film.rain.generate pane rain seed tick index = ok none := by
  rw [generate_eq pane rain seed tick index admitted, produce_chance_zero pane rain seed tick index zero]

theorem produce_chance_full (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (active : index.val < rain.attempts.val)
    (full : rain.chance_permille.val = 1000) :
    produce pane rain seed tick index = some (candidate pane rain seed tick index) := by
  have cutoff : ¬index.val ≥ rain.attempts.val := by omega
  have hit : ¬(draws seed tick index).chance.val % 1000 ≥ rain.chance_permille.val := by
    rw [full]
    have bounded := Nat.mod_lt (draws seed tick index).chance.val (by omega : 0 < 1000)
    omega
  simp only [produce, if_neg cutoff, if_neg hit]

theorem chance_full (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (admitted : Admitted pane rain)
    (active : index.val < rain.attempts.val) (full : rain.chance_permille.val = 1000) :
    film.rain.generate pane rain seed tick index = ok (some (candidate pane rain seed tick index)) := by
  rw [generate_eq pane rain seed tick index admitted, produce_chance_full pane rain seed tick index active full]

theorem generate_no_failure (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (admitted : Admitted pane rain) (error : Error) :
    film.rain.generate pane rain seed tick index ≠ fail error := by
  rw [generate_eq pane rain seed tick index admitted]
  simp

theorem generate_no_divergence (pane : film.Pane) (rain : film.Rain) (seed : film.Seed)
    (tick : film.Tick) (index : U32) (admitted : Admitted pane rain) :
    film.rain.generate pane rain seed tick index ≠ div := by
  rw [generate_eq pane rain seed tick index admitted]
  simp

end Navier.SourceProofs.Film.Rain


/-- info: 'Navier.SourceProofs.Film.Rain.littleEndian64_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.littleEndian64_length

/-- info: 'Navier.SourceProofs.Film.Rain.littleEndian32_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.littleEndian32_length

/-- info: 'Navier.SourceProofs.Film.Rain.preimage_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.preimage_length

/-- info: 'Navier.SourceProofs.Film.Rain.preimage_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.preimage_layout

/-- info: 'Navier.SourceProofs.Film.Rain.hash_loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.hash_loop_eq

/-- info: 'Navier.SourceProofs.Film.Rain.hash_bytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.hash_bytes_eq

/-- info: 'Navier.SourceProofs.Film.Rain.draw_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.draw_eq

/-- info: 'Navier.SourceProofs.Film.Rain.generate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.generate_eq

/-- info: 'Navier.SourceProofs.Film.Rain.public_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.public_eq

/-- info: 'Navier.SourceProofs.Film.Rain.produce_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.produce_some_iff

/-- info: 'Navier.SourceProofs.Film.Rain.candidate_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.candidate_fields

/-- info: 'Navier.SourceProofs.Film.Rain.produced_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.produced_valid

/-- info: 'Navier.SourceProofs.Film.Rain.generate_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.generate_some_iff

/-- info: 'Navier.SourceProofs.Film.Rain.produce_out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.produce_out_of_range

/-- info: 'Navier.SourceProofs.Film.Rain.out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.out_of_range

/-- info: 'Navier.SourceProofs.Film.Rain.produce_chance_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.produce_chance_zero

/-- info: 'Navier.SourceProofs.Film.Rain.chance_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.chance_zero

/-- info: 'Navier.SourceProofs.Film.Rain.produce_chance_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.produce_chance_full

/-- info: 'Navier.SourceProofs.Film.Rain.chance_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.chance_full

/-- info: 'Navier.SourceProofs.Film.Rain.generate_no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.generate_no_failure

/-- info: 'Navier.SourceProofs.Film.Rain.generate_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Rain.generate_no_divergence
