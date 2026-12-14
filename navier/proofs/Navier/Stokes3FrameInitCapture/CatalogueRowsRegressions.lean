import Navier.Stokes3FrameInitCapture.CatalogueRows
import Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions

/-! Truncation, exact zero skips and actual paired catalogue execution. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Frequency (coordinate)
open CatalogueRows

private def three {T : Type} (a b c : T) : Array T 3#usize := Array.make 3#usize [a,b,c]
private def mode : PhaseFrequency.Modes := three 0#i32 0#i32 0#i32
private def lattice : PhaseFrequency.Frequencies := three 0#i64 0#i64 0#i64
private def matrix : PhaseFrequency.Matrix := three lattice lattice lattice
private def zeroTurn : PhaseTurn.Turn := ⟨0#u32,1#u32⟩
private def zeroSpan : PhaseTurn.Span := ⟨0#u32,1#u32⟩
private def phase : PhaseTurn.Phase := ⟨⟨.X,.Positive,zeroTurn,Array.make 2#usize [zeroTurn,zeroTurn],Array.make 2#usize [zeroSpan,zeroSpan]⟩,
  three zeroTurn zeroTurn zeroTurn⟩
private def amplitude : ModeTrace.Amplitudes := three FixedEnclosureRegressions.oneAmplitude
  FixedEnclosureRegressions.negativeAmplitude FixedEnclosureRegressions.twoAmplitude
private def beta (i : Fin 3) : ℝ := if i.val=0 then 1 else if i.val=1 then -1 else 2

private theorem members : FrameValues.Members amplitude beta := by
  intro i
  fin_cases i <;> norm_num [amplitude,beta,coordinate,three,Array.make,
    FixedEnclosure.rawContains,FixedEnclosure.dyadicValue,FixedEnclosureRegressions.oneAmplitude,
    FixedEnclosureRegressions.negativeAmplitude,FixedEnclosureRegressions.twoAmplitude]

private theorem active : ¬ RawZero amplitude := by
  intro zero
  have impossible := (zero 0).1
  norm_num [amplitude,coordinate,three,Array.make,FixedEnclosureRegressions.oneAmplitude] at impossible

private theorem frequency_call : row.frame_frequency matrix mode = ok (.Ok lattice) := by
  have rowCall : row.frame_frequency_row lattice mode = ok (.Ok 0#i64) := by
    rw [PhaseFrequency.Internal.row_equation]
    have first : PhaseFrequency.Internal.step 0#i64 (coordinate lattice 0) (coordinate mode 0) = some 0#i64 := by decide
    have second : PhaseFrequency.Internal.step 0#i64 (coordinate lattice 1) (coordinate mode 1) = some 0#i64 := by decide
    have third : PhaseFrequency.Internal.step 0#i64 (coordinate lattice 2) (coordinate mode 2) = some 0#i64 := by decide
    simp only [first,second,third]
  unfold row.frame_frequency
  simp [PhaseFrequency.Internal.index_zero,PhaseFrequency.Internal.index_one,PhaseFrequency.Internal.index_two,
    matrix,three,Array.make,coordinate,rowCall,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem zero_word (n d : U64) (positive : 0 < d.val) : row.word 0#i128 n d = ok 0#u64 := by
  obtain ⟨out,called,value⟩ := PhaseWord.word_returns 0#i128 n d positive
  have zero : out.val=0 := by simpa [PhaseWord.target] using value
  have same : out=0#u64 := UScalar.eq_of_val_eq zero
  simpa only [same] using called

private theorem turn_call : row.frame_turn mode lattice phase = ok 0#u64 := by
  have raw : row.raw_phase_word mode phase.input_phases = ok 0#u64 := by
    have called := PhaseTurn.Internal.raw_calls mode phase.input_phases 0#u64 0#u64 0#u64
      (by exact zero_word _ _ (by decide)) (by exact zero_word _ _ (by decide)) (by exact zero_word _ _ (by decide))
    exact called
  have mid : row.midpoint_word phase.patch lattice = ok 0#u64 := by
    have called := PhaseTurn.Internal.midpoint_calls phase.patch lattice 0#u64 0#u64 0#u64 0#u64 0#u64
      (by exact zero_word _ _ (by decide)) (by exact zero_word _ _ (by decide))
      (by exact zero_word _ _ (by decide)) (by exact zero_word _ _ (by decide)) (by exact zero_word _ _ (by decide))
    exact called
  simp only [row.frame_turn,raw,mid,bind_tc_ok]
  rfl

private theorem negative_call : CatalogueRows.negateLabel lattice = ok lattice := by
  have n : (-.0#i64)=ok 0#i64 := by
    obtain ⟨out,called,value⟩ := spec_imp_exists (IScalar.neg_step 0#i64 (by norm_num [IScalar.min,I64.min]))
    have same : out=0#i64 := IScalar.eq_of_val_eq (by simpa using value)
    change (-.0#i64) = ok out at called
    simpa only [same] using called
  simp only [CatalogueRows.negateLabel,core.array.Array.map,Collections.mapState,lattice,three,Array.make,
    row.frame_catalogue_rows.closure.Insts.CoreOpsFunctionFnMutTupleI64I64.call_mut,n,bind_tc_ok]
  rfl

private theorem mode_returns : ∃ v c, row.frame_mode mode amplitude matrix phase = ok (.Ok (lattice,v,c)) := by
  obtain ⟨one,oneCall,_,oneBound⟩ := FixedEnclosureRegressions.one_fixed_returns
  obtain ⟨negative,negativeCall,_,negativeBound⟩ := FixedEnclosureRegressions.negative_fixed_returns
  obtain ⟨two,twoCall,_,twoBound⟩ := FixedEnclosureRegressions.two_fixed_returns
  let fixed : Fin 3 → PhaseNormalization.Words := fun i => if i.val=0 then one else if i.val=1 then negative else two
  have fixedCalls : ∀ i, row.fixed_enclosure (coordinate amplitude i) = ok (.Ok (fixed i)) := by
    intro i
    fin_cases i
    · simpa [amplitude,coordinate,three,Array.make,fixed] using oneCall
    · simpa [amplitude,coordinate,three,Array.make,fixed] using negativeCall
    · simpa [amplitude,coordinate,three,Array.make,fixed] using twoCall
  have caps : ∀ i, -FrameValuesArithmetic.valueCap ≤ (PhaseNormalization.endpoint (fixed i) 0).val ∧
      (PhaseNormalization.endpoint (fixed i) 1).val ≤ FrameValuesArithmetic.valueCap := by
    intro i
    fin_cases i
    · simpa [fixed,FrameValuesArithmetic.valueCap] using ⟨(abs_le.mp (oneBound 0)).1,(abs_le.mp (oneBound 1)).2⟩
    · simpa [fixed,FrameValuesArithmetic.valueCap] using ⟨(abs_le.mp (negativeBound 0)).1,(abs_le.mp (negativeBound 1)).2⟩
    · simpa [fixed,FrameValuesArithmetic.valueCap] using ⟨(abs_le.mp (twoBound 0)).1,(abs_le.mp (twoBound 1)).2⟩
  obtain ⟨phases,phaseCall,bounds⟩ := PhaseTrig.phase_of_word_encloses 0#u64
  obtain ⟨v,c,valuesCall,_⟩ := FrameValues.returns_of_fixed_calls amplitude beta _ phases members bounds fixed fixedCalls caps
  have neg : core.num.I64.checked_neg 0#i64 = ok (some 0#i64) := by
    obtain ⟨out,called,value⟩ := Scalar.checked_neg_returns 0#i64 (by norm_num [I64.min])
    have same : out=0#i64 := IScalar.eq_of_val_eq (by simpa using value)
    simpa only [same] using called
  refine ⟨v,c,?_⟩
  have iz : Array.index_usize lattice 0#usize = ok 0#i64 := by simpa [lattice,three,Array.make,coordinate] using PhaseFrequency.Internal.index_zero lattice
  have io : Array.index_usize lattice 1#usize = ok 0#i64 := by simpa [lattice,three,Array.make,coordinate] using PhaseFrequency.Internal.index_one lattice
  have it : Array.index_usize lattice 2#usize = ok 0#i64 := by simpa [lattice,three,Array.make,coordinate] using PhaseFrequency.Internal.index_two lattice
  unfold row.frame_mode
  simp only [frequency_call,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,iz,io,it,neg,
    core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,reduceIte,turn_call,phaseCall,
    PhaseTurn.Internal.index_two_zero,PhaseTurn.Internal.index_two_one,valuesCall]
  rfl

private theorem push_pair (fs : Supports) (vs : Values) (v c : ModeTrace.Values)
    (i next : Usize) (inc : i+1#usize=ok next)
    (roomF : fs.val.length+2 ≤ Usize.max) (roomV : vs.val.length+2 ≤ Usize.max)
    (modeCall : row.frame_mode mode amplitude matrix phase = ok (.Ok (lattice,v,c))) :
    ∃ outF outV, CatalogueRows.Internal.emit mode amplitude matrix phase fs vs i =
      ok (.cont (true,outF,outV,next)) ∧ outF.val=fs.val++[lattice,lattice] ∧ outV.val=vs.val++[v,c] := by
  obtain ⟨fs1,f1,f1Value⟩ := spec_imp_exists (alloc.vec.Vec.push_spec fs lattice (by omega))
  obtain ⟨vs1,v1,v1Value⟩ := spec_imp_exists (alloc.vec.Vec.push_spec vs v (by omega))
  have roomF1 : fs1.val.length < Usize.max := by rw [f1Value,List.length_append]; simp only [List.length_cons,List.length_nil]; omega
  have roomV1 : vs1.val.length < Usize.max := by rw [v1Value,List.length_append]; simp only [List.length_cons,List.length_nil]; omega
  obtain ⟨fs2,f2,f2Value⟩ := spec_imp_exists (alloc.vec.Vec.push_spec fs1 lattice roomF1)
  obtain ⟨vs2,v2,v2Value⟩ := spec_imp_exists (alloc.vec.Vec.push_spec vs1 c roomV1)
  refine ⟨fs2,vs2,?_,?_,?_⟩
  · unfold CatalogueRows.Internal.emit
    simp only [modeCall,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    change (do
      let fs1 ← alloc.vec.Vec.push fs lattice
      let vs1 ← alloc.vec.Vec.push vs v
      let negative ← negateLabel lattice
      let fs2 ← alloc.vec.Vec.push fs1 negative
      let vs2 ← alloc.vec.Vec.push vs1 c
      CatalogueRows.Internal.advance true fs2 vs2 i) = _
    simp only [f1,v1,negative_call,f2,v2,bind_tc_ok,CatalogueRows.Internal.advance,inc]
  · rw [f2Value,f1Value,List.append_assoc]
    rfl
  · rw [v2Value,v1Value,List.append_assoc]
    rfl

private def oneModes : Modes := ⟨[mode],by scalar_tac⟩
private def oneTerminal : Terminal := ⟨[amplitude],by scalar_tac⟩

private theorem min_call (modes : Modes) (terminal : Terminal) (word : Usize)
    (value : word.val=CatalogueRows.count modes terminal) :
    Aeneas.Std.core.cmp.Ord.min.trait_default Aeneas.Std.core.cmp.OrdUsize modes.len terminal.len = ok word := by
  obtain ⟨out,called,meaning⟩ := CatalogueRows.Internal.count_returns modes terminal
  have same : out=word := UScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called

/-- A normal catalogue actually emits two stored zero labels with nonzero raw amplitudes. -/
theorem nonempty_pair : ∃ fs vs,
    row.frame_catalogue_rows oneModes oneTerminal matrix phase true = ok (.Ok (fs,vs)) ∧
      fs.val=[lattice,lattice] ∧ vs.val.length=2 := by
  obtain ⟨v,c,modeCall⟩ := mode_returns
  obtain ⟨fs,vs,emitted,fContent,vContent⟩ := push_pair (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) v c
    0#usize 1#usize (PhaseTurn.Internal.usize_add _ _ _ (by decide)) (by scalar_tac) (by scalar_tac) modeCall
  have body : row.frame_catalogue_rows_loop.body oneModes oneTerminal matrix phase 1#usize true
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (.cont (true,fs,vs,1#usize)) := by
    rw [CatalogueRows.Internal.body_inside _ _ _ _ _ _ _ _ _ (by rfl) (by decide)]
    change (if RawZero amplitude then
      CatalogueRows.Internal.advance true (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
      else CatalogueRows.Internal.emit mode amplitude matrix phase
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize) = _
    simpa only [if_neg active] using emitted
  refine ⟨fs,vs,?_,?_,?_⟩
  · unfold row.frame_catalogue_rows
    dsimp only
    rw [min_call _ _ 1#usize rfl,bind_tc_ok]
    unfold row.frame_catalogue_rows_loop
    rw [loop]
    dsimp only
    rw [body]
    dsimp only
    rw [loop]
    dsimp only
    rw [CatalogueRows.Internal.body_done _ _ _ _ _ _ _ _ _ (by decide)]
  · exact fContent
  · rw [vContent]
    rfl

private theorem run_one (modes : Modes) (terminal : Terminal) (normal : Bool) (fs : Supports) (vs : Values)
    (size : CatalogueRows.count modes terminal = 1)
    (body : row.frame_catalogue_rows_loop.body modes terminal matrix phase 1#usize normal
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (.cont (normal,fs,vs,1#usize))) :
    row.frame_catalogue_rows modes terminal matrix phase normal = ok (.Ok (fs,vs)) := by
  unfold row.frame_catalogue_rows
  dsimp only
  rw [min_call _ _ 1#usize size.symm,bind_tc_ok]
  unfold row.frame_catalogue_rows_loop
  rw [loop]
  dsimp only
  rw [body]
  dsimp only
  rw [loop]
  dsimp only
  rw [CatalogueRows.Internal.body_done _ _ _ _ _ _ _ _ _ (by decide)]

private theorem emit_body (modes : Modes) (terminal : Terminal) (limit index next : Usize)
    (fs outF : Supports) (vs outV : Values)
    (size : limit.val=CatalogueRows.count modes terminal) (inside : index.val<CatalogueRows.count modes terminal)
    (m : modeAt modes terminal ⟨index.val,inside⟩=mode)
    (b : terminalAt modes terminal ⟨index.val,inside⟩=amplitude)
    (called : CatalogueRows.Internal.emit mode amplitude matrix phase fs vs index=ok (.cont (true,outF,outV,next))) :
    row.frame_catalogue_rows_loop.body modes terminal matrix phase limit true fs vs index=ok (.cont (true,outF,outV,next)) := by
  rw [CatalogueRows.Internal.body_inside _ _ _ _ _ _ _ _ _ size inside]
  change (if RawZero (terminalAt modes terminal ⟨index.val,inside⟩) then _ else _) = _
  rw [m,b,if_neg active]
  exact called

private def twoModes : Modes := ⟨[mode,three 2147483647#i32 2147483647#i32 2147483647#i32],by scalar_tac⟩

/-- The unmatched mode suffix is outside the actual min-zip traversal. -/
theorem unequal_lengths : ∃ fs vs,
    row.frame_catalogue_rows twoModes oneTerminal matrix phase true=ok (.Ok (fs,vs)) ∧
    twoModes.val.length=2 ∧ oneTerminal.val.length=1 ∧ fs.val=[lattice,lattice] ∧ vs.val.length=2 := by
  obtain ⟨v,c,modeCall⟩ := mode_returns
  obtain ⟨fs,vs,emitted,fContent,vContent⟩ := push_pair (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) v c
    0#usize 1#usize (PhaseTurn.Internal.usize_add _ _ _ (by decide)) (by scalar_tac) (by scalar_tac) modeCall
  have body := emit_body twoModes oneTerminal 1#usize 0#usize 1#usize _ fs _ vs rfl (by decide) rfl rfl emitted
  refine ⟨fs,vs,run_one _ _ true fs vs rfl body,rfl,rfl,fContent,?_⟩
  rw [vContent]
  rfl

private def zeroAmplitude : ModeTrace.Amplitudes :=
  let z : cartesian.stokes3.certificate.dyadic.Enclosure :=
    ⟨⟨0#i128,2147483647#i32⟩,⟨0#i128,(-2147483648)#i32⟩⟩
  three z z z

private theorem zeroRaw : RawZero zeroAmplitude := by intro i; fin_cases i <;> exact ⟨rfl,rfl⟩

private def zeroTerminal : Terminal := ⟨[zeroAmplitude],by scalar_tac⟩

/-- Raw zero ignores noncanonical and mutually different endpoint exponents. -/
theorem noncanonical_zero_skips :
    RawZero zeroAmplitude ∧
    (coordinate zeroAmplitude 0).lo.exponent.val=2147483647 ∧
    (coordinate zeroAmplitude 0).hi.exponent.val= -2147483648 ∧
    row.frame_catalogue_rows oneModes zeroTerminal matrix phase true =
      ok (.Ok (alloc.vec.Vec.new _,alloc.vec.Vec.new _)) := by
  refine ⟨zeroRaw,rfl,rfl,?_⟩
  apply run_one _ _ true _ _ rfl
  rw [CatalogueRows.Internal.body_inside _ _ _ _ _ _ _ _ _ rfl (by decide)]
  change (if RawZero zeroAmplitude then
    CatalogueRows.Internal.advance true (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
    else CatalogueRows.Internal.emit mode zeroAmplitude matrix phase
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize) = _
  rw [if_pos zeroRaw]
  simp only [CatalogueRows.Internal.advance,PhaseTurn.Internal.usize_add 0#usize 1#usize 1#usize (by decide),bind_tc_ok]

private def uncertainAmplitude : ModeTrace.Amplitudes :=
  three ⟨⟨(-1)#i128,0#i32⟩,⟨1#i128,0#i32⟩⟩
    ⟨⟨0#i128,0#i32⟩,⟨0#i128,0#i32⟩⟩ ⟨⟨0#i128,0#i32⟩,⟨0#i128,0#i32⟩⟩

/-- Semantic zero membership is weaker than the exact raw skip predicate. -/
theorem zero_membership_is_not_skip :
    FrameValues.Members uncertainAmplitude (fun _ => 0) ∧ ¬RawZero uncertainAmplitude := by
  constructor
  · intro i
    fin_cases i <;> norm_num [uncertainAmplitude,three,Array.make,coordinate,
      FixedEnclosure.rawContains,FixedEnclosure.dyadicValue]
  · intro zero
    have impossible := (zero 0).1
    norm_num [uncertainAmplitude,coordinate,three,Array.make] at impossible

/-- Tangential rows emit nothing even for active nonzero raw amplitudes. -/
theorem tangent_empty : row.frame_catalogue_rows oneModes oneTerminal matrix phase false =
    ok (.Ok (alloc.vec.Vec.new _,alloc.vec.Vec.new _)) := by
  apply run_one _ _ false _ _ rfl
  rw [CatalogueRows.Internal.body_inside _ _ _ _ _ _ _ _ _ rfl (by decide)]
  change CatalogueRows.Internal.advance false _ _ 0#usize = _
  simp only [CatalogueRows.Internal.advance,PhaseTurn.Internal.usize_add 0#usize 1#usize 1#usize (by decide),bind_tc_ok]

private def interleavedModes : Modes := ⟨[mode,three 2147483647#i32 0#i32 0#i32,mode],by scalar_tac⟩
private def interleavedTerminal : Terminal := ⟨[amplitude,zeroAmplitude,amplitude],by scalar_tac⟩

private theorem run_three (fs1 fs3 : Supports) (vs1 vs3 : Values)
    (b0 : row.frame_catalogue_rows_loop.body interleavedModes interleavedTerminal matrix phase 3#usize true
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize=ok (.cont (true,fs1,vs1,1#usize)))
    (b1 : row.frame_catalogue_rows_loop.body interleavedModes interleavedTerminal matrix phase 3#usize true
      fs1 vs1 1#usize=ok (.cont (true,fs1,vs1,2#usize)))
    (b2 : row.frame_catalogue_rows_loop.body interleavedModes interleavedTerminal matrix phase 3#usize true
      fs1 vs1 2#usize=ok (.cont (true,fs3,vs3,3#usize))) :
    row.frame_catalogue_rows interleavedModes interleavedTerminal matrix phase true=ok (.Ok (fs3,vs3)) := by
  unfold row.frame_catalogue_rows
  dsimp only
  rw [min_call _ _ 3#usize rfl,bind_tc_ok]
  unfold row.frame_catalogue_rows_loop
  rw [loop]
  dsimp only
  rw [b0]
  dsimp only
  rw [loop]
  dsimp only
  rw [b1]
  dsimp only
  rw [loop]
  dsimp only
  rw [b2]
  dsimp only
  rw [loop]
  dsimp only
  rw [CatalogueRows.Internal.body_done _ _ _ _ _ _ _ _ _ (by decide)]

/-- Two active original indices surround a skipped raw zero; pair order is retained. -/
theorem interleaved_pairs : ∃ fs vs,
    row.frame_catalogue_rows interleavedModes interleavedTerminal matrix phase true=ok (.Ok (fs,vs)) ∧
    fs.val=[lattice,lattice,lattice,lattice] ∧ vs.val.length=4 ∧
    PairedPrefix interleavedModes interleavedTerminal matrix phase true 3 fs.val vs.val := by
  obtain ⟨v,c,modeCall⟩ := mode_returns
  obtain ⟨fs1,vs1,e0,f0,v0⟩ := push_pair (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) v c
    0#usize 1#usize (PhaseTurn.Internal.usize_add _ _ _ (by decide)) (by scalar_tac) (by scalar_tac) modeCall
  obtain ⟨fs3,vs3,e2,f2,v2⟩ := push_pair fs1 vs1 v c 2#usize 3#usize
    (PhaseTurn.Internal.usize_add _ _ _ (by decide))
    (by rw [f0]; change 2+2≤Usize.max; scalar_tac)
    (by rw [v0]; change 2+2≤Usize.max; scalar_tac) modeCall
  have b0 := emit_body interleavedModes interleavedTerminal 3#usize 0#usize 1#usize _ fs1 _ vs1 rfl (by decide) rfl rfl e0
  have b1 : row.frame_catalogue_rows_loop.body interleavedModes interleavedTerminal matrix phase 3#usize true
      fs1 vs1 1#usize=ok (.cont (true,fs1,vs1,2#usize)) := by
    rw [CatalogueRows.Internal.body_inside _ _ _ _ _ _ _ _ _ rfl (by decide)]
    change (if RawZero zeroAmplitude then CatalogueRows.Internal.advance true fs1 vs1 1#usize
      else CatalogueRows.Internal.emit (three 2147483647#i32 0#i32 0#i32) zeroAmplitude matrix phase fs1 vs1 1#usize) = _
    rw [if_pos zeroRaw]
    simp only [CatalogueRows.Internal.advance,PhaseTurn.Internal.usize_add 1#usize 1#usize 2#usize (by decide),bind_tc_ok]
  have b2 := emit_body interleavedModes interleavedTerminal 3#usize 2#usize 3#usize fs1 fs3 vs1 vs3 rfl (by decide) rfl rfl e2
  have called := run_three fs1 fs3 vs1 vs3 b0 b1 b2
  refine ⟨fs3,vs3,called,?_,?_,CatalogueRows.successful _ _ _ _ _ _ _ called⟩
  · rw [f2,f0]
    rfl
  · rw [v2,v0]
    rfl

private def overflowMode : PhaseFrequency.Modes := three 2#i32 (-2)#i32 0#i32
private def overflowRow : PhaseFrequency.Frequencies := three 9223372036854775807#i64 9223372036854775807#i64 0#i64
private def overflowMatrix : PhaseFrequency.Matrix := three overflowRow lattice lattice
private def refusalModes : Modes := ⟨[overflowMode,mode],by scalar_tac⟩
private def refusalTerminal : Terminal := ⟨[amplitude,amplitude],by scalar_tac⟩

private theorem frequency_refuses : row.frame_frequency overflowMatrix overflowMode =
    ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  have first : PhaseFrequency.Internal.step 0#i64 (coordinate overflowRow 0) (coordinate overflowMode 0) = none := by decide
  have rowCall : row.frame_frequency_row overflowRow overflowMode =
      ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
    rw [PhaseFrequency.Internal.row_equation,first]
  unfold row.frame_frequency
  simp only [PhaseFrequency.Internal.index_zero,bind_tc_ok]
  change (do
    let r ← row.frame_frequency_row overflowRow overflowMode
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue _ => _
    | .Break _ => _) = _
  simp only [rowCall,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rfl

private theorem mode_refuses (p : PhaseTurn.Phase) : row.frame_mode overflowMode amplitude overflowMatrix p =
    ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  unfold row.frame_mode
  simp only [frequency_refuses,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rfl

/-- The first checked product refuses before phase use, pushes or the second original index. -/
theorem early_capacity_refusal (p : PhaseTurn.Phase) :
    PhaseFrequency.dot overflowRow overflowMode=0 ∧
    row.frame_catalogue_rows refusalModes refusalTerminal overflowMatrix p true=
      ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  constructor
  · norm_num [PhaseFrequency.dot,overflowRow,overflowMode,coordinate,three,Array.make]
  · have body : row.frame_catalogue_rows_loop.body refusalModes refusalTerminal overflowMatrix p 2#usize true
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize=
        ok (.done (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity)) := by
      rw [CatalogueRows.Internal.body_inside _ _ _ _ _ _ _ _ _ rfl (by decide)]
      change (if RawZero amplitude then
        CatalogueRows.Internal.advance true (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
        else CatalogueRows.Internal.emit overflowMode amplitude overflowMatrix p
          (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize) = _
      rw [if_neg active]
      unfold CatalogueRows.Internal.emit
      simp only [mode_refuses,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
      rfl
    unfold row.frame_catalogue_rows
    dsimp only
    rw [min_call _ _ 2#usize rfl,bind_tc_ok]
    unfold row.frame_catalogue_rows_loop
    rw [loop]
    dsimp only
    rw [body]

/-- Each stored pair retains the actual same-index mode call and conjugate map. -/
theorem paired_index_contact : ∃ fs vs,
    row.frame_catalogue_rows oneModes oneTerminal matrix phase true=ok (.Ok (fs,vs)) ∧
    ∃ pair : CatalogueRows.Pair oneModes oneTerminal matrix phase,
      pair.index.val=0 ∧ fs.val[0]?=some pair.lattice ∧ fs.val[1]?=some pair.negative ∧
      vs.val[0]?=some pair.value ∧ vs.val[1]?=some pair.conjugate := by
  obtain ⟨fs,vs,called,labels,_⟩ := nonempty_pair
  have trace := CatalogueRows.successful _ _ _ _ _ _ _ called
  obtain ⟨pair,first,second,value,conj⟩ := trace.indexed 0 (by rw [labels]; decide)
  refine ⟨fs,vs,called,pair,?_,first,second,value,conj⟩
  have bounded := pair.index.isLt
  change pair.index.val < 1 at bounded
  omega

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.nonempty_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.nonempty_pair

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.unequal_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.unequal_lengths

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.noncanonical_zero_skips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.noncanonical_zero_skips

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.zero_membership_is_not_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.zero_membership_is_not_skip

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.tangent_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.tangent_empty

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.interleaved_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.interleaved_pairs

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.early_capacity_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.early_capacity_refusal

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.paired_index_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions.paired_index_contact

end Navier.Stokes3FrameInitCapture.CatalogueRowsRegressions
