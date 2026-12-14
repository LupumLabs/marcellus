import Navier.Channel3.Certificate.SourceRows

/-! The actual bounded accuracy assembler and its complete stored-word table.
No field interpretation or finite CFD equation is a premise of these results. -/

open Aeneas Aeneas.Std Result Finset WP

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.SourceAssembly

open NavierChannel3AccuracySource.cartesian.channel3
open NavierChannel3AccuracySource.cartesian.channel3.transport.accuracy.rows
open SourceRows

abbrev Terms := Array QuarticTerm3 46#usize

def quartic (coefficient : I16) (first second third fourth : U64) : QuarticTerm3 :=
  ⟨coefficient, Array.make 4#usize [first, second, third, fourth]⟩

private theorem read_array {α : Type} {n : Usize} (values : Array α n)
    (i : Usize) (inside : i.val < n.val) :
    Array.index_usize values i = ok (arrayAt values ⟨i.val, inside⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec values i (by simpa only [Array.length_eq] using inside))
  simpa only [arrayAt, same] using called

private theorem update_array {α : Type} {n : Usize} (values : Array α n)
    (i : Usize) (value : α) (inside : i.val < n.val) :
    Array.update values i value = ok (values.set i value) := by
  obtain ⟨after, called, same⟩ := spec_imp_exists
    (Array.update_spec values i value (by simpa only [Array.length_eq] using inside))
  simpa only [same] using called

private theorem at_set {α : Type} {n : Usize} (values : Array α n)
    (i : Usize) (value : α) (j : Fin n.val) :
    arrayAt (values.set i value) j = if i.val = j.val then value else arrayAt values j := by
  simp only [arrayAt, Array.set_val_eq, List.getElem_set]

private theorem at_repeat {α : Type} {n : Usize} (value : α) (i : Fin n.val) :
    arrayAt (Array.repeat n value) i = value := by
  simp [arrayAt, Array.repeat]

def fourScale (m : ChannelMethod3) : I16 :=
  I16.ofIntCore (4 * (SourceTemporal.descriptor m).scale.val) (by cases m <;> decide)

def negFourScale (m : ChannelMethod3) : I16 :=
  I16.ofIntCore (-4 * (SourceTemporal.descriptor m).scale.val) (by cases m <;> decide)

def sign (m : ChannelMethod3) (side : Fin 2) : I16 :=
  I16.ofIntCore (if side.val = 0 then -(SourceTemporal.descriptor m).scale.val
    else (SourceTemporal.descriptor m).scale.val) (by cases m <;> fin_cases side <;> decide)

def wallScale (words : RowWords3) (m : ChannelMethod3) (ready : Ready words) (side : Fin 2) : I16 :=
  I16.ofIntCore (4 * (SourceTemporal.descriptor m).scale.val * (arrayAt words.walls side).val) (by
    have bounded := ready.walls side
    cases m with
    | BackwardEuler =>
      change -32768 ≤ 4 * 1 * (arrayAt words.walls side).val ∧
        4 * 1 * (arrayAt words.walls side).val < 32768
      omega
    | RadauIIA =>
      change -32768 ≤ 4 * 2 * (arrayAt words.walls side).val ∧
        4 * 2 * (arrayAt words.walls side).val < 32768
      omega)

def timeCoefficient (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (column : Fin 2) : I16 :=
  I16.ofIntCore (4 * (SourceTemporal.entry m stage column).val) (by
    cases m <;> fin_cases stage <;> fin_cases column <;> decide)

def oldCoefficient (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) : I16 :=
  I16.ofIntCore (-4 * (SourceTemporal.source m stage).val) (by
    cases m <;> fin_cases stage <;> decide)

@[simp] theorem fourScale_val (m : ChannelMethod3) :
    (fourScale m).val = 4 * (SourceTemporal.descriptor m).scale.val := by
  simp [fourScale]

@[simp] theorem negFourScale_val (m : ChannelMethod3) :
    (negFourScale m).val = -4 * (SourceTemporal.descriptor m).scale.val := by
  simp [negFourScale]

@[simp] theorem sign_val (m : ChannelMethod3) (side : Fin 2) :
    (sign m side).val = if side.val = 0 then -(SourceTemporal.descriptor m).scale.val
      else (SourceTemporal.descriptor m).scale.val := by
  simp [sign]

@[simp] theorem wallScale_val (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (side : Fin 2) :
    (wallScale words m ready side).val =
      4 * (SourceTemporal.descriptor m).scale.val * (arrayAt words.walls side).val := by
  simp [wallScale]

@[simp] theorem timeCoefficient_val (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (column : Fin 2) :
    (timeCoefficient m stage column).val = 4 * (SourceTemporal.entry m stage column).val := by
  simp [timeCoefficient]

@[simp] theorem oldCoefficient_val (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) :
    (oldCoefficient m stage).val = -4 * (SourceTemporal.source m stage).val := by
  simp [oldCoefficient]

private theorem mul_eq (x y product : I16) (value : product.val = x.val * y.val) :
    x * y = ok product := by
  obtain ⟨result, called, same⟩ := spec_imp_exists
    (I16.mul_spec (x := x) (y := y)
      (by have := IScalar.hBounds product; scalar_tac)
      (by have := IScalar.hBounds product; scalar_tac))
  have identical : result = product := by scalar_tac
  simpa only [identical] using called

private theorem four_scale_call (m : ChannelMethod3) :
    4#i16 * (SourceTemporal.descriptor m).scale = ok (fourScale m) := by
  apply mul_eq
  simp

private theorem neg_four_scale_call (m : ChannelMethod3) :
    (-4)#i16 * (SourceTemporal.descriptor m).scale = ok (negFourScale m) := by
  apply mul_eq
  simp

private theorem wall_scale_call (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (side : Fin 2) :
    fourScale m * arrayAt words.walls side = ok (wallScale words m ready side) := by
  apply mul_eq
  simp

private theorem time_coefficient_call (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (column : Fin 2) :
    4#i16 * SourceTemporal.entry m stage column = ok (timeCoefficient m stage column) := by
  apply mul_eq
  simp

private theorem old_coefficient_call (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) :
    (-4)#i16 * SourceTemporal.source m stage = ok (oldCoefficient m stage) := by
  apply mul_eq
  simp

def indexWord (index : Nat) (small : index < 64) : Usize :=
  Usize.ofNatCore index (by scalar_tac)

@[simp] theorem indexWord_val (index : Nat) (small : index < 64) :
    (indexWord index small).val = index := rfl

private theorem small_add (x y : Usize) (small : x.val + y.val < 64) :
    x + y = ok (indexWord (x.val + y.val) small) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists (Usize.add_spec (x := x) (y := y) (by scalar_tac))
  have same : result = indexWord (x.val + y.val) small :=
    UScalar.eq_of_val_eq (by simpa only [indexWord_val] using value)
  simpa only [same] using called

private theorem small_mul (x y : Usize) (small : x.val * y.val < 64) :
    x * y = ok (indexWord (x.val * y.val) small) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists (Usize.mul_spec (x := x) (y := y) (by scalar_tac))
  have same : result = indexWord (x.val * y.val) small :=
    UScalar.eq_of_val_eq (by simpa only [indexWord_val] using value)
  simpa only [same] using called

private def put (terms : Terms) (index : Nat) (inside : index < 46) (term : QuarticTerm3) : Terms :=
  terms.set (indexWord index (by omega)) term

private theorem at_put (terms : Terms) (index : Nat) (inside : index < 46)
    (term : QuarticTerm3) (i : Fin 46) :
    arrayAt (put terms index inside term) i = if index = i.val then term else arrayAt terms i := by
  simp only [put, at_set, indexWord_val]
  rfl

def fluxTerm (words : RowWords3) (m : ChannelMethod3) (direction : Fin 3) (side : Fin 2)
    (part : Fin 4) : QuarticTerm3 :=
  let inverse := arrayAt words.inverse direction
  match arrayAt words.flux (slot direction side) with
  | .Interior values =>
    arrayAt (Array.make 4#usize [
      quartic (sign m side) words.timestep inverse (arrayAt values (0 : Fin 4)) (arrayAt values (2 : Fin 4)),
      quartic (sign m side) words.timestep inverse (arrayAt values (0 : Fin 4)) (arrayAt values (3 : Fin 4)),
      quartic (sign m side) words.timestep inverse (arrayAt values (1 : Fin 4)) (arrayAt values (2 : Fin 4)),
      quartic (sign m side) words.timestep inverse (arrayAt values (1 : Fin 4)) (arrayAt values (3 : Fin 4))]) part
  | .Cut value => if part.val = 0 then quartic (sign m side) words.timestep inverse value value
    else QuarticTerm3.ZERO
  | .Closed => QuarticTerm3.ZERO

def viscousTerm (words : RowWords3) (m : ChannelMethod3) (ready : Ready words)
    (direction : Fin 3) (side : Fin 2) (part : Fin 2) : QuarticTerm3 :=
  let rate := arrayAt words.rates direction
  match arrayAt words.neighbors (slot direction side) with
  | some neighbor => if part.val = 0 then quartic (fourScale m) words.timestep rate words.selected ONE
    else quartic (negFourScale m) words.timestep rate neighbor ONE
  | none => if direction.val = 1 ∧ part.val = 0 then
      quartic (wallScale words m ready side) words.timestep rate words.selected ONE
    else QuarticTerm3.ZERO

private def fluxUpdate (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (direction : Fin 3) (side : Fin 2) : Terms :=
  let start := 3 + 4 * (slot direction side).val
  have bound := (slot direction side).isLt
  match arrayAt words.flux (slot direction side) with
  | .Interior values =>
    put (put (put (put terms start (by omega)
      (quartic (sign m side) words.timestep (arrayAt words.inverse direction)
        (arrayAt values (0 : Fin 4)) (arrayAt values (2 : Fin 4))))
      (start + 1) (by omega)
      (quartic (sign m side) words.timestep (arrayAt words.inverse direction)
        (arrayAt values (0 : Fin 4)) (arrayAt values (3 : Fin 4))))
      (start + 2) (by omega)
      (quartic (sign m side) words.timestep (arrayAt words.inverse direction)
        (arrayAt values (1 : Fin 4)) (arrayAt values (2 : Fin 4))))
      (start + 3) (by omega)
      (quartic (sign m side) words.timestep (arrayAt words.inverse direction)
        (arrayAt values (1 : Fin 4)) (arrayAt values (3 : Fin 4)))
  | .Cut value => put terms start (by omega)
      (quartic (sign m side) words.timestep (arrayAt words.inverse direction) value value)
  | .Closed => terms

private def viscousUpdate (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (direction : Fin 3) (side : Fin 2) : Terms :=
  let start := 27 + 2 * (slot direction side).val
  have bound := (slot direction side).isLt
  let rate := arrayAt words.rates direction
  match arrayAt words.neighbors (slot direction side) with
  | some neighbor =>
    put (put terms start (by omega) (quartic (fourScale m) words.timestep rate words.selected ONE))
      (start + 1) (by omega) (quartic (negFourScale m) words.timestep rate neighbor ONE)
  | none => if direction.val = 1 then
      put terms start (by omega) (quartic (wallScale words m ready side) words.timestep rate words.selected ONE)
    else terms

private def boundaryUpdate (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (direction : Fin 3) (side : Fin 2) : Terms :=
  viscousUpdate (fluxUpdate terms words m direction side) words m ready direction side

private theorem negative_scale_call (m : ChannelMethod3) :
    -. (SourceTemporal.descriptor m).scale = ok (sign m (0 : Fin 2)) := by
  cases m <;> rfl

private theorem positive_sign (m : ChannelMethod3) :
    sign m (1 : Fin 2) = (SourceTemporal.descriptor m).scale := by
  cases m <;> rfl

private theorem negative_sign_val (m : ChannelMethod3) :
    (sign m (0 : Fin 2)).val = -(SourceTemporal.descriptor m).scale.val := by
  cases m <;> rfl

attribute [local simp] small_add small_mul read_array update_array
  four_scale_call neg_four_scale_call wall_scale_call negative_scale_call positive_sign negative_sign_val

private theorem side_body (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (direction : Fin 3) (side : Fin 2) :
    RowWords3.terms_loop0_loop0.body words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls (SourceTemporal.descriptor m).scale
      (indexWord direction.val (by have := direction.isLt; omega)) terms
      (indexWord side.val (by have := side.isLt; omega)) =
    ok (.cont (boundaryUpdate terms words m ready direction side,
      indexWord (side.val + 1) (by have := side.isLt; omega))) := by
  have lower := wall_scale_call words m ready (0 : Fin 2)
  have upper := wall_scale_call words m ready (1 : Fin 2)
  cases flux : arrayAt words.flux (slot direction side) <;>
    cases neighbor : arrayAt words.neighbors (slot direction side) <;>
    fin_cases direction <;> fin_cases side
  all_goals simp_all [RowWords3.terms_loop0_loop0.body, indexWord, UScalar.eq_equiv,
    boundaryUpdate, fluxUpdate, viscousUpdate, put, slot, quartic, arrayAt]

private def sides (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (direction : Fin 3) : Terms :=
  boundaryUpdate (boundaryUpdate terms words m ready direction 0) words m ready direction 1

private theorem inner_step (terms after : Terms) (words : RowWords3) (m : ChannelMethod3)
    (direction side next : Usize)
    (actual : RowWords3.terms_loop0_loop0.body words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls (SourceTemporal.descriptor m).scale direction terms side =
      ok (.cont (after, next))) :
    RowWords3.terms_loop0_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls terms (SourceTemporal.descriptor m).scale direction side =
    RowWords3.terms_loop0_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls after (SourceTemporal.descriptor m).scale direction next := by
  unfold RowWords3.terms_loop0_loop0
  rw [loop.eq_def]
  simp only [actual]

private theorem inner_finished (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (direction : Usize) :
    RowWords3.terms_loop0_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls terms (SourceTemporal.descriptor m).scale direction
      (indexWord 2 (by decide)) = ok terms := by
  unfold RowWords3.terms_loop0_loop0
  rw [loop.eq_def]
  rfl

private theorem sides_source (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (direction : Fin 3) :
    RowWords3.terms_loop0_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls terms (SourceTemporal.descriptor m).scale
      (indexWord direction.val (by have := direction.isLt; omega)) (indexWord 0 (by decide)) =
      ok (sides terms words m ready direction) := by
  exact (inner_step _ _ _ _ _ _ _ (side_body terms words m ready direction ⟨0, by decide⟩)).trans
    ((inner_step _ _ _ _ _ _ _ (side_body
      (boundaryUpdate terms words m ready direction 0) words m ready direction ⟨1, by decide⟩)).trans
      (inner_finished _ _ _ _))

private theorem direction_body (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (direction : Fin 3) :
    RowWords3.terms_loop0.body words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls (SourceTemporal.descriptor m).scale terms
      (indexWord direction.val (by have := direction.isLt; omega)) =
    ok (.cont (sides terms words m ready direction,
      indexWord (direction.val + 1) (by have := direction.isLt; omega))) := by
  have actual : RowWords3.terms_loop0_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls terms (SourceTemporal.descriptor m).scale
      (indexWord direction.val (by have := direction.isLt; omega)) 0#usize =
      ok (sides terms words m ready direction) := sides_source terms words m ready direction
  have active : indexWord direction.val (by have := direction.isLt; omega) < 3#usize := by
    change direction.val < 3
    exact direction.isLt
  have next : indexWord direction.val (by have := direction.isLt; omega) + 1#usize =
      ok (indexWord (direction.val + 1) (by have := direction.isLt; omega)) := by
    convert small_add
      (indexWord direction.val (by have := direction.isLt; omega)) 1#usize
      (by have := direction.isLt; simp only [indexWord_val]; scalar_tac) using 1
    with_unfolding_all rfl
  simp only [RowWords3.terms_loop0.body, if_pos active, actual, next, bind_tc_ok]

private theorem outer_step (terms after : Terms) (words : RowWords3) (m : ChannelMethod3)
    (direction next : Usize)
    (actual : RowWords3.terms_loop0.body words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls (SourceTemporal.descriptor m).scale terms direction =
      ok (.cont (after, next))) :
    RowWords3.terms_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls terms (SourceTemporal.descriptor m).scale direction =
    RowWords3.terms_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls after (SourceTemporal.descriptor m).scale next := by
  unfold RowWords3.terms_loop0
  rw [loop.eq_def]
  simp only [actual]

private theorem outer_finished (terms : Terms) (words : RowWords3) (m : ChannelMethod3) :
    RowWords3.terms_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls terms (SourceTemporal.descriptor m).scale
      (indexWord 3 (by decide)) = ok terms := by
  unfold RowWords3.terms_loop0
  rw [loop.eq_def]
  rfl

private def spatialTerms (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) : Terms :=
  sides (sides (sides terms words m ready 0) words m ready 1) words m ready 2

private theorem spatial_source (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) :
    RowWords3.terms_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls terms (SourceTemporal.descriptor m).scale
      (indexWord 0 (by decide)) = ok (spatialTerms terms words m ready) := by
  exact (outer_step _ _ _ _ _ _ (direction_body terms words m ready ⟨0, by decide⟩)).trans
    ((outer_step _ _ _ _ _ _ (direction_body (sides terms words m ready 0) words m ready ⟨1, by decide⟩)).trans
      ((outer_step _ _ _ _ _ _ (direction_body
        (sides (sides terms words m ready 0) words m ready 1) words m ready ⟨2, by decide⟩)).trans
        (outer_finished _ _ _)))

private def temporalTerms (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) : Terms :=
  put (put (put (Array.repeat 46#usize QuarticTerm3.ZERO) 0 (by decide)
    (quartic (timeCoefficient m stage 0) words.first ONE ONE ONE)) 1 (by decide)
    (quartic (timeCoefficient m stage 1) words.second ONE ONE ONE)) 2 (by decide)
    (quartic (oldCoefficient m stage) words.old ONE ONE ONE)

private def assembled (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) : Terms :=
  let inverse := arrayAt words.inverse ⟨words.component.val, ready.component⟩
  put (put (put (spatialTerms (temporalTerms words m stage) words m ready) 39 (by decide)
    (quartic (negFourScale m) words.timestep inverse (arrayAt words.pressure (0 : Fin 2)) ONE))
    40 (by decide)
    (quartic (fourScale m) words.timestep inverse (arrayAt words.pressure (1 : Fin 2)) ONE))
    41 (by decide) (quartic (negFourScale m) words.timestep words.force ONE ONE)

/-- The generated assembler terminates and every checked operation succeeds under
the explicit integer safety bounds. -/
theorem assembly_total (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) :
    RowWords3.terms words (SourceTemporal.descriptor m) (SourceTemporal.stageWord m stage) =
      ok (assembled words m stage ready) := by
  have first := SourceTemporal.coefficient_call m stage (0 : Fin 2)
  have second := SourceTemporal.coefficient_call m stage (1 : Fin 2)
  have source := SourceTemporal.source_call m stage
  change temporal.Temporal3.coefficient (SourceTemporal.descriptor m) (SourceTemporal.stageWord m stage)
    0#usize = ok (SourceTemporal.entry m stage 0) at first
  change temporal.Temporal3.coefficient (SourceTemporal.descriptor m) (SourceTemporal.stageWord m stage)
    1#usize = ok (SourceTemporal.entry m stage 1) at second
  with_unfolding_all simp only [RowWords3.terms, first, second, source, bind_tc_ok,
    time_coefficient_call, old_coefficient_call, temporal.Temporal3.impl.scale,
    four_scale_call, neg_four_scale_call]
  with_unfolding_all simp (disch := first | exact ready.component | decide) only
    [update_array, read_array, bind_tc_ok]
  have inverse := read_array words.inverse words.component ready.component
  simp only [inverse, bind_tc_ok]
  change (do
    let terms ← RowWords3.terms_loop0 words.selected words.timestep words.inverse words.rates
      words.flux words.neighbors words.walls (temporalTerms words m stage)
      (SourceTemporal.descriptor m).scale (indexWord 0 (by decide))
    ok (put (put (put terms 39 (by decide) (quartic (negFourScale m) words.timestep
      (arrayAt words.inverse ⟨words.component.val, ready.component⟩) (arrayAt words.pressure (0 : Fin 2)) ONE))
      40 (by decide) (quartic (fourScale m) words.timestep
      (arrayAt words.inverse ⟨words.component.val, ready.component⟩) (arrayAt words.pressure (1 : Fin 2)) ONE))
      41 (by decide) (quartic (negFourScale m) words.timestep words.force ONE ONE))) = _
  exact congrArg (fun result => result >>= fun terms => ok
    (put (put (put terms 39 (by decide) (quartic (negFourScale m) words.timestep
      (arrayAt words.inverse ⟨words.component.val, ready.component⟩) (arrayAt words.pressure (0 : Fin 2)) ONE))
      40 (by decide) (quartic (fourScale m) words.timestep
      (arrayAt words.inverse ⟨words.component.val, ready.component⟩) (arrayAt words.pressure (1 : Fin 2)) ONE))
      41 (by decide) (quartic (negFourScale m) words.timestep words.force ONE ONE)))
    (spatial_source _ _ _ ready)

private def fluxCell (fallback : QuarticTerm3) (words : RowWords3) (m : ChannelMethod3)
    (direction : Fin 3) (side : Fin 2) (part : Fin 4) : QuarticTerm3 :=
  match arrayAt words.flux (slot direction side) with
  | .Interior _ => fluxTerm words m direction side part
  | .Cut _ => if part.val = 0 then fluxTerm words m direction side part else fallback
  | .Closed => fallback

private def viscousCell (fallback : QuarticTerm3) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (direction : Fin 3) (side : Fin 2) (part : Fin 2) : QuarticTerm3 :=
  match arrayAt words.neighbors (slot direction side) with
  | some _ => viscousTerm words m ready direction side part
  | none => if direction.val = 1 ∧ part.val = 0 then
      viscousTerm words m ready direction side part else fallback

private theorem fluxCell_zero (words : RowWords3) (m : ChannelMethod3)
    (direction : Fin 3) (side : Fin 2) (part : Fin 4) :
    fluxCell QuarticTerm3.ZERO words m direction side part = fluxTerm words m direction side part := by
  cases called : arrayAt words.flux (slot direction side)
  all_goals simp only [fluxCell, fluxTerm, called]
  all_goals split_ifs
  all_goals rfl

private theorem viscousCell_zero (words : RowWords3) (m : ChannelMethod3) (ready : Ready words)
    (direction : Fin 3) (side : Fin 2) (part : Fin 2) :
    viscousCell QuarticTerm3.ZERO words m ready direction side part =
      viscousTerm words m ready direction side part := by
  cases called : arrayAt words.neighbors (slot direction side)
  all_goals simp only [viscousCell, viscousTerm, called]
  all_goals split_ifs
  all_goals rfl

private theorem at_quad0 {α : Type} (a b c d : α) :
    arrayAt (Array.make 4#usize [a, b, c, d]) (0 : Fin 4) = a := rfl

private theorem at_quad1 {α : Type} (a b c d : α) :
    arrayAt (Array.make 4#usize [a, b, c, d]) (1 : Fin 4) = b := rfl

private theorem at_quad2 {α : Type} (a b c d : α) :
    arrayAt (Array.make 4#usize [a, b, c, d]) (2 : Fin 4) = c := rfl

private theorem at_quad3 {α : Type} (a b c d : α) :
    arrayAt (Array.make 4#usize [a, b, c, d]) (3 : Fin 4) = d := rfl

private theorem at_make {α : Type} (n : Usize) (values : List α) (length : values.length = n.val)
    (i : Fin n.val) : arrayAt (Array.make n values length) i =
      values[i.val]'(by simpa only [length] using i.isLt) := rfl

section Reads

attribute [local simp] fluxUpdate viscousUpdate fluxCell viscousCell fluxTerm viscousTerm
  at_put at_quad0 at_quad1 at_quad2 at_quad3

private theorem flux_read (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (direction : Fin 3) (side : Fin 2) (i : Fin 46) :
    arrayAt (fluxUpdate terms words m direction side) i =
      let start := 3 + 4 * (slot direction side).val
      if start = i.val then fluxCell (arrayAt terms i) words m direction side 0
      else if start + 1 = i.val then fluxCell (arrayAt terms i) words m direction side 1
      else if start + 2 = i.val then fluxCell (arrayAt terms i) words m direction side 2
      else if start + 3 = i.val then fluxCell (arrayAt terms i) words m direction side 3
      else arrayAt terms i := by
  cases called : arrayAt words.flux (slot direction side)
  all_goals simp_all
  all_goals split_ifs
  all_goals first | (with_unfolding_all rfl) | omega

private theorem viscous_read (terms : Terms) (words : RowWords3) (m : ChannelMethod3)
    (ready : Ready words) (direction : Fin 3) (side : Fin 2) (i : Fin 46) :
    arrayAt (viscousUpdate terms words m ready direction side) i =
      let start := 27 + 2 * (slot direction side).val
      if start = i.val then viscousCell (arrayAt terms i) words m ready direction side 0
      else if start + 1 = i.val then viscousCell (arrayAt terms i) words m ready direction side 1
      else arrayAt terms i := by
  cases called : arrayAt words.neighbors (slot direction side)
  all_goals simp_all
  all_goals split_ifs
  all_goals try simp_all

end Reads

/-- Every native slot, including unfilled boundary entries and the final four
zero padding terms. The order is the actual source order. -/
def sourceTable (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) : Terms :=
  let inverse := arrayAt words.inverse ⟨words.component.val, ready.component⟩
  Array.make 46#usize [
    quartic (timeCoefficient m stage 0) words.first ONE ONE ONE,
    quartic (timeCoefficient m stage 1) words.second ONE ONE ONE,
    quartic (oldCoefficient m stage) words.old ONE ONE ONE,
    fluxTerm words m 0 0 0,
    fluxTerm words m 0 0 1,
    fluxTerm words m 0 0 2,
    fluxTerm words m 0 0 3,
    fluxTerm words m 0 1 0,
    fluxTerm words m 0 1 1,
    fluxTerm words m 0 1 2,
    fluxTerm words m 0 1 3,
    fluxTerm words m 1 0 0,
    fluxTerm words m 1 0 1,
    fluxTerm words m 1 0 2,
    fluxTerm words m 1 0 3,
    fluxTerm words m 1 1 0,
    fluxTerm words m 1 1 1,
    fluxTerm words m 1 1 2,
    fluxTerm words m 1 1 3,
    fluxTerm words m 2 0 0,
    fluxTerm words m 2 0 1,
    fluxTerm words m 2 0 2,
    fluxTerm words m 2 0 3,
    fluxTerm words m 2 1 0,
    fluxTerm words m 2 1 1,
    fluxTerm words m 2 1 2,
    fluxTerm words m 2 1 3,
    viscousTerm words m ready 0 0 0,
    viscousTerm words m ready 0 0 1,
    viscousTerm words m ready 0 1 0,
    viscousTerm words m ready 0 1 1,
    viscousTerm words m ready 1 0 0,
    viscousTerm words m ready 1 0 1,
    viscousTerm words m ready 1 1 0,
    viscousTerm words m ready 1 1 1,
    viscousTerm words m ready 2 0 0,
    viscousTerm words m ready 2 0 1,
    viscousTerm words m ready 2 1 0,
    viscousTerm words m ready 2 1 1,
    quartic (negFourScale m) words.timestep inverse (arrayAt words.pressure (0 : Fin 2)) ONE,
    quartic (fourScale m) words.timestep inverse (arrayAt words.pressure (1 : Fin 2)) ONE,
    quartic (negFourScale m) words.timestep words.force ONE ONE,
    QuarticTerm3.ZERO,
    QuarticTerm3.ZERO,
    QuarticTerm3.ZERO,
    QuarticTerm3.ZERO]

attribute [local simp] flux_read viscous_read at_put at_repeat at_make fluxCell_zero viscousCell_zero

private theorem assembled_slots (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) (i : Fin 46) :
    arrayAt (assembled words m stage ready) i = arrayAt (sourceTable words m stage ready) i := by
  fin_cases i
  all_goals simp [assembled, spatialTerms, sides, boundaryUpdate, temporalTerms, sourceTable,
    slot]

private theorem table_eq_assembled (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) :
    assembled words m stage ready = sourceTable words m stage ready := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp only [Array.length_eq]
  · intro index inside _
    have small : index < 46 := by scalar_tac
    exact assembled_slots words m stage ready ⟨index, small⟩

/-- The exact emitted assembler returns the complete forty-six-slot source table. -/
theorem terms_source (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) :
    RowWords3.terms words (SourceTemporal.descriptor m) (SourceTemporal.stageWord m stage) =
      ok (sourceTable words m stage ready) :=
  (assembly_total words m stage ready).trans (congrArg Result.ok (table_eq_assembled words m stage ready))

theorem returned_table (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) (terms : Terms)
    (actual : RowWords3.terms words (SourceTemporal.descriptor m) (SourceTemporal.stageWord m stage) = ok terms) :
    terms = sourceTable words m stage ready :=
  Result.ok.inj (actual.symm.trans (terms_source words m stage ready))

/-- One equation for every native slot; the table contains all zero entries too. -/
theorem returned_slot (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) (terms : Terms)
    (actual : RowWords3.terms words (SourceTemporal.descriptor m) (SourceTemporal.stageWord m stage) = ok terms)
    (i : Fin 46) : arrayAt terms i = arrayAt (sourceTable words m stage ready) i :=
  congrArg (fun values : Terms => arrayAt values i) (returned_table words m stage ready terms actual)

theorem returned_padding (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) (terms : Terms)
    (actual : RowWords3.terms words (SourceTemporal.descriptor m) (SourceTemporal.stageWord m stage) = ok terms)
    (i : Fin 46) (padding : 42 ≤ i.val) : arrayAt terms i = QuarticTerm3.ZERO := by
  have same := returned_table words m stage ready terms actual
  subst terms
  rcases i with ⟨index, inside⟩
  change 42 ≤ index at padding
  have possibilities : index = 42 ∨ index = 43 ∨ index = 44 ∨ index = 45 := by omega
  rcases possibilities with rfl | rfl | rfl | rfl <;> rfl

private theorem rowQ_list (terms : Terms) : rowQ terms = (terms.val.map termQ).sum := by
  have values : List.ofFn (fun i : Fin 46 => arrayAt terms i) = terms.val := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, Array.length_eq]
      rfl
    · intro index inside _
      simp only [List.getElem_ofFn, arrayAt]
  calc
    rowQ terms = (List.ofFn (fun i : Fin 46 => termQ (arrayAt terms i))).sum :=
      (Fin.sum_ofFn _).symm
    _ = ((List.ofFn (fun i : Fin 46 => arrayAt terms i)).map termQ).sum := by
      rw [List.map_ofFn]
      rfl
    _ = (terms.val.map termQ).sum := by rw [values]

theorem quarticQ (coefficient : I16) (first second third fourth : U64) :
    termQ (quartic coefficient first second third fourth) =
      (coefficient.val : ℚ) * (wordQ first * wordQ second * wordQ third * wordQ fourth) := by
  simp only [termQ, quartic, Fin.prod_univ_four, at_quad0, at_quad1, at_quad2, at_quad3]

private theorem flux_sum (words : RowWords3) (m : ChannelMethod3) (direction : Fin 3) (side : Fin 2) :
    (∑ part : Fin 4, termQ (fluxTerm words m direction side part)) =
      (sign m side).val * wordQ words.timestep * wordQ (arrayAt words.inverse direction) *
        fourFluxQ (arrayAt words.flux (slot direction side)) := by
  cases called : arrayAt words.flux (slot direction side)
  all_goals by_cases lower : side = 0
  all_goals simp_all [fluxTerm, Fin.sum_univ_four, quarticQ, fourFluxQ, termQ_zero]
  all_goals ring

private theorem viscous_sum (words : RowWords3) (m : ChannelMethod3) (ready : Ready words)
    (direction : Fin 3) (side : Fin 2) :
    (∑ part : Fin 2, termQ (viscousTerm words m ready direction side part)) =
      4 * ((SourceTemporal.descriptor m).scale.val : ℚ) * wordQ words.timestep *
        wordQ (arrayAt words.rates direction) * viscousBoundaryQ words direction side := by
  cases called : arrayAt words.neighbors (slot direction side)
  all_goals by_cases vertical : direction.val = 1
  all_goals simp [viscousTerm, viscousBoundaryQ, called, vertical, Fin.sum_univ_two,
    quarticQ, wordQ_one, termQ_zero]
  all_goals ring

/-- The actual source table denotes the grouped original-word polynomial.
Finiteness belongs to the separate binary64 interpretation boundary. -/
theorem sourceTable_denotes (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) :
    rowQ (sourceTable words m stage ready) = polynomialQ words m stage ready.component := by
  have f00 := flux_sum words m (0 : Fin 3) (0 : Fin 2)
  have f01 := flux_sum words m (0 : Fin 3) (1 : Fin 2)
  have f10 := flux_sum words m (1 : Fin 3) (0 : Fin 2)
  have f11 := flux_sum words m (1 : Fin 3) (1 : Fin 2)
  have f20 := flux_sum words m (2 : Fin 3) (0 : Fin 2)
  have f21 := flux_sum words m (2 : Fin 3) (1 : Fin 2)
  have v00 := viscous_sum words m ready (0 : Fin 3) (0 : Fin 2)
  have v01 := viscous_sum words m ready (0 : Fin 3) (1 : Fin 2)
  have v10 := viscous_sum words m ready (1 : Fin 3) (0 : Fin 2)
  have v11 := viscous_sum words m ready (1 : Fin 3) (1 : Fin 2)
  have v20 := viscous_sum words m ready (2 : Fin 3) (0 : Fin 2)
  have v21 := viscous_sum words m ready (2 : Fin 3) (1 : Fin 2)
  simp only [Fin.sum_univ_four, negative_sign_val, positive_sign, Int.cast_neg] at f00 f01 f10 f11 f20 f21
  simp only [Fin.sum_univ_two] at v00 v01 v10 v11 v20 v21
  rw [rowQ_list]
  simp only [sourceTable, Array.make, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termQ_zero, quarticQ, wordQ_one, mul_one, timeCoefficient_val, oldCoefficient_val,
    fourScale_val, negFourScale_val, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
    polynomialQ, convection4Q, viscousQ, Fin.sum_univ_three]
  linear_combination f00 + f01 + f10 + f11 + f20 + f21 + v00 + v01 + v10 + v11 + v20 + v21

theorem successful_denotation (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) (terms : Terms)
    (actual : RowWords3.terms words (SourceTemporal.descriptor m) (SourceTemporal.stageWord m stage) = ok terms) :
    rowQ terms = polynomialQ words m stage ready.component :=
  (congrArg rowQ (returned_table words m stage ready terms actual)).trans
    (sourceTable_denotes words m stage ready)

/-- Total assembly, every slot, and its exact denotation from the safety bounds. -/
theorem assembly_exact (words : RowWords3) (m : ChannelMethod3)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method m))) (ready : Ready words) :
    ∃ terms, RowWords3.terms words (SourceTemporal.descriptor m) (SourceTemporal.stageWord m stage) = ok terms ∧
      (∀ i : Fin 46, arrayAt terms i = arrayAt (sourceTable words m stage ready) i) ∧
      rowQ terms = polynomialQ words m stage ready.component :=
  ⟨sourceTable words m stage ready, terms_source words m stage ready, fun _ => rfl,
    sourceTable_denotes words m stage ready⟩

end Navier.Channel3.Certificate.SourceAssembly
