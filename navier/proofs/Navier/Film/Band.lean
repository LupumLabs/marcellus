import Navier.FilmSource.Funs
import Navier.Film

/-! First inclusive band, including the production last-band fallback. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource

namespace Navier.SourceProofs.Film.Band

def select (volume : Nat) : List film.VolumeBand → Option film.VolumeBand
  | [] => none
  | band :: rest => if volume ≤ band.max_volume_nl.val then some band else select volume rest

def lastBand (law : film.FilmLaw) : film.VolumeBand :=
  law.bands.val[7]'(by have h := law.bands.property; simp_all)

def lookupFrom (law : film.FilmLaw) (volume : U32) (index : Nat) : film.VolumeBand :=
  (select volume.val (law.bands.val.drop index)).getD (lastBand law)

def lookup (law : film.FilmLaw) (volume : U32) : film.VolumeBand :=
  lookupFrom law volume 0

def First (volume : Nat) (bands : List film.VolumeBand) (band : film.VolumeBand) : Prop :=
  ∃ index, ∃ bound : index < bands.length,
    band = bands[index] ∧ volume ≤ band.max_volume_nl.val ∧
    ∀ earlier, (prior : earlier < index) → volume > (bands[earlier]'(by omega)).max_volume_nl.val

def Returned (law : film.FilmLaw) (volume : U32) (band : film.VolumeBand) : Prop :=
  First volume.val law.bands.val band ∨
    ((∀ candidate ∈ law.bands.val, volume.val > candidate.max_volume_nl.val) ∧ band = lastBand law)

private theorem select_none (volume : Nat) (bands : List film.VolumeBand) :
    select volume bands = none ↔ ∀ band ∈ bands, volume > band.max_volume_nl.val := by
  induction bands with
  | nil => simp [select]
  | cons band rest ih =>
    simp only [select]
    by_cases hitBand : volume ≤ band.max_volume_nl.val
    · simp [hitBand]
    · simp [hitBand, ih, (by omega : band.max_volume_nl.val < volume)]

private theorem select_some (volume : Nat) (bands : List film.VolumeBand) (band : film.VolumeBand) :
    select volume bands = some band ↔ First volume bands band := by
  induction bands with
  | nil => simp [select, First]
  | cons head rest ih =>
    by_cases hitBand : volume ≤ head.max_volume_nl.val
    · simp only [select, if_pos hitBand, Option.some.injEq]
      constructor
      · intro same; subst band; exact ⟨0, by simp, rfl, hitBand, by intro i hi; omega⟩
      · rintro ⟨i, bound, location, hit, prior⟩
        cases i with
        | zero => simpa using location.symm
        | succ i => have h := prior 0 (by omega); simp at h; omega
    · simp only [select, if_neg hitBand, ih]
      constructor
      · rintro ⟨i, bound, location, hit, prior⟩
        refine ⟨i + 1, by simpa using bound, by simpa using location, hit, ?_⟩
        intro j hj
        cases j with
        | zero => simp; omega
        | succ j => simpa using prior j (by omega)
      · rintro ⟨i, bound, location, hit, prior⟩
        cases i with
        | zero => simp at location; subst band; omega
        | succ i =>
          exact ⟨i, by simpa using bound, by simpa using location, hit,
            by intro j hj; simpa using prior (j + 1) (by omega)⟩

theorem lookup_returned (law : film.FilmLaw) (volume : U32) :
    Returned law volume (lookup law volume) := by
  unfold lookup lookupFrom
  simp only [List.drop_zero]
  cases selected : select volume.val law.bands.val with
  | none => exact Or.inr ⟨(select_none _ _).mp selected, rfl⟩
  | some band => exact Or.inl ((select_some _ _ _).mp selected)

private theorem lookup_next (law : film.FilmLaw) (volume : U32) (index : Nat)
    (active : index < law.bands.val.length) :
    lookupFrom law volume index =
      if volume.val ≤ law.bands.val[index].max_volume_nl.val then law.bands.val[index]
      else lookupFrom law volume (index + 1) := by
  unfold lookupFrom
  rw [List.drop_eq_getElem_cons active]
  simp only [select]
  split <;> simp

private theorem read_band (law : film.FilmLaw) (index : Usize) (bound : index.val < 8) :
    Array.index_usize law.bands index = ok (law.bands.val[index.val]'(by simpa using bound)) := by
  obtain ⟨band, called, value⟩ := spec_imp_exists
    (Array.index_usize_spec law.bands index (by simpa using bound))
  simpa only [value] using called

private theorem body_spec (law : film.FilmLaw) (volume : U32) (index : Usize)
    (bound : index.val ≤ 8) :
    film.FilmLaw.band_loop.body law volume index
      ⦃ flow => match flow with
        | .cont next => next.val ≤ 8 ∧ next.val > index.val ∧
            lookupFrom law volume next.val = lookupFrom law volume index.val
        | .done band => band = lookupFrom law volume index.val ⦄ := by
  have size : (Slice.len (Array.to_slice law.bands)).val = 8 := by simp
  by_cases active : index.val < 8
  · have condition : index < Slice.len (Array.to_slice law.bands) := by change index.val < _; rw [size]; exact active
    have length : index.val < law.bands.val.length := by simpa using active
    let band := law.bands.val[index.val]'length
    have recurrence := lookup_next law volume index.val length
    by_cases hitBand : volume.val ≤ band.max_volume_nl.val
    · have test : volume ≤ band.max_volume_nl := hitBand
      dsimp only [band] at hitBand test
      simp only [film.FilmLaw.band_loop.body, lift, bind_tc_ok, if_pos condition,
        read_band law index active, if_pos test, spec_ok]
      rw [if_pos hitBand] at recurrence
      exact recurrence.symm
    · have test : ¬ volume ≤ band.max_volume_nl := hitBand
      dsimp only [band] at hitBand test
      obtain ⟨next, called, value⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have advanced : next.val = index.val + 1 := by simpa using value
      simp only [film.FilmLaw.band_loop.body, lift, bind_tc_ok, if_pos condition,
        read_band law index active, if_neg test, called, spec_ok]
      exact ⟨by omega, by omega, by rw [advanced]; simpa only [if_neg hitBand] using recurrence.symm⟩
  · have condition : ¬ index < Slice.len (Array.to_slice law.bands) := by change ¬ index.val < _; rw [size]; exact active
    have finished : index.val = 8 := by omega
    simp only [film.FilmLaw.band_loop.body, lift, bind_tc_ok, if_neg condition, read_band law 7#usize (by simp), spec_ok]
    simp [lookupFrom, finished, select, lastBand]

theorem loop_spec (law : film.FilmLaw) (volume : U32) (index : Usize) (bound : index.val ≤ 8) :
    film.FilmLaw.band_loop law volume index ⦃ band => band = lookupFrom law volume index.val ⦄ := by
  unfold film.FilmLaw.band_loop
  apply loop.spec_decr_nat
    (measure := fun i => 8 - i.val)
    (inv := fun i => i.val ≤ 8 ∧ lookupFrom law volume i.val = lookupFrom law volume index.val)
    (post := fun band => band = lookupFrom law volume index.val)
  · intro current invariant
    apply spec_mono (body_spec law volume current invariant.1)
    intro flow result
    cases flow with
    | cont next =>
      obtain ⟨bounded, increased, same⟩ := result
      exact ⟨⟨bounded, same.trans invariant.2⟩, by omega⟩
    | done band => exact result.trans invariant.2
  · exact ⟨bound, rfl⟩

theorem band_eq (law : film.FilmLaw) (volume : U32) :
    film.FilmLaw.band law volume = ok (lookup law volume) := by
  obtain ⟨band, called, equal⟩ := spec_imp_exists (loop_spec law volume 0#usize (by simp))
  simpa [equal, film.FilmLaw.band, lookup] using called

theorem band_returns (law : film.FilmLaw) (volume : U32) (band : film.VolumeBand)
    (actual : film.FilmLaw.band law volume = ok band) : Returned law volume band := by
  have equal := Result.ok.inj ((band_eq law volume).symm.trans actual)
  exact equal ▸ lookup_returned law volume

theorem returned_lookup {law : film.FilmLaw} {volume : U32} {band : film.VolumeBand}
    (specification : Returned law volume band) : lookup law volume = band := by
  rcases specification with first | fallback
  · have selected := (select_some _ _ _).mpr first
    simp [lookup, lookupFrom, selected]
  · have selected := (select_none _ _).mpr fallback.1
    simp [lookup, lookupFrom, selected, fallback.2]

theorem band_return_iff (law : film.FilmLaw) (volume : U32) (band : film.VolumeBand) :
    film.FilmLaw.band law volume = ok band ↔ Returned law volume band := by
  exact ⟨band_returns law volume band,
    fun specification => (band_eq law volume).trans (congrArg ok (returned_lookup specification))⟩

theorem returned_unique {law : film.FilmLaw} {volume : U32} {first second : film.VolumeBand}
    (a : Returned law volume first) (b : Returned law volume second) : first = second :=
  (returned_lookup a).symm.trans (returned_lookup b)

theorem band_no_failure (law : film.FilmLaw) (volume : U32) (error : Error) :
    film.FilmLaw.band law volume ≠ fail error := by rw [band_eq]; simp

theorem band_no_divergence (law : film.FilmLaw) (volume : U32) :
    film.FilmLaw.band law volume ≠ div := by rw [band_eq]; simp

def meaning (band : film.VolumeBand) : Navier.Film.Band :=
  ⟨band.max_volume_nl.val, band.slide_cells_per_tick.val⟩

/-- Coverage is separate from total lookup; order and positive ceilings are unnecessary. -/
def Covered (law : film.FilmLaw) (volume : U32) : Prop :=
  ∃ band, select volume.val law.bands.val = some band

def Covering (law : film.FilmLaw) : Prop := ∀ volume, Covered law volume

private theorem select_speed (volume : Nat) (bands : List film.VolumeBand) (band : film.VolumeBand)
    (selected : select volume bands = some band) :
    Navier.Film.speedAt volume (bands.map meaning) = band.slide_cells_per_tick.val := by
  induction bands with
  | nil => simp [select] at selected
  | cons head rest ih =>
    by_cases hitBand : volume ≤ head.max_volume_nl.val
    · simp only [select, if_pos hitBand, Option.some.injEq] at selected
      simp [Navier.Film.speedAt, meaning, hitBand, ← selected]
    · simp only [select, if_neg hitBand] at selected
      simpa [Navier.Film.speedAt, meaning, hitBand] using ih selected

theorem lookup_speedAt (law : film.FilmLaw) (volume : U32) (covered : Covered law volume) :
    (lookup law volume).slide_cells_per_tick.val =
      Navier.Film.speedAt volume.val (law.bands.val.map meaning) := by
  obtain ⟨band, selected⟩ := covered
  simp only [lookup, lookupFrom, List.drop_zero, selected, Option.getD_some]
  exact (select_speed _ _ _ selected).symm

theorem last_ceiling_covering (law : film.FilmLaw)
    (ceiling : (lastBand law).max_volume_nl.val = U32.max) :
    Covering law := by
  intro volume
  cases selected : select volume.val law.bands.val with
  | some band => exact ⟨band, selected⟩
  | none =>
    have missed := (select_none _ _).mp selected (lastBand law)
      (by exact List.getElem_mem (l := law.bands.val) (n := 7) (by simp))
    have upper : volume.val ≤ U32.max := by scalar_tac
    rw [ceiling] at missed
    omega

end Navier.SourceProofs.Film.Band


/-- info: 'Navier.SourceProofs.Film.Band.lookup_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.lookup_returned

/-- info: 'Navier.SourceProofs.Film.Band.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.loop_spec

/-- info: 'Navier.SourceProofs.Film.Band.band_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.band_eq

/-- info: 'Navier.SourceProofs.Film.Band.band_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.band_returns

/-- info: 'Navier.SourceProofs.Film.Band.returned_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.returned_lookup

/-- info: 'Navier.SourceProofs.Film.Band.band_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.band_return_iff

/-- info: 'Navier.SourceProofs.Film.Band.returned_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.returned_unique

/-- info: 'Navier.SourceProofs.Film.Band.band_no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.band_no_failure

/-- info: 'Navier.SourceProofs.Film.Band.band_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.band_no_divergence

/-- info: 'Navier.SourceProofs.Film.Band.lookup_speedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.lookup_speedAt

/-- info: 'Navier.SourceProofs.Film.Band.last_ceiling_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Band.last_ceiling_covering
