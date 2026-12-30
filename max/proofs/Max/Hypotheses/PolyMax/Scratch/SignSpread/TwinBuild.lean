import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinFamily

/-! # Simultaneous realization at arbitrary size and early time

Each column runs a different reversal of the same fixed positive
charges. The pair of starting points for each row is independent of
the column. Even retaining just its left-hand member produces an
arbitrarily large set of different starts with identical observations.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBuild

open TwinSites TwinRows TwinLayout TwinAway TwinField TwinTurn TwinWindow TwinChoice TwinHill
open TwinFamily TwinSeparate ReplaySites Set

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {r ε δ τ : ℝ} {a b : Fin m → ℝ} {z : Fin m → Fin k → ℝ}

def pick (a b : Fin m → ℝ) (g : Fin m) (s : Bool) := if s then b g else a g

theorem choose [NeZero k] (w : Ready m k τ r ε δ)
    (rows : ∀ g, Row g r ε δ (a g) (b g) (z g)) :
    Nonempty (Family m k τ) := by
  have inSeg (g : Fin m) (s : Bool) : pick a b g s ∈ Icc (-r) r := by
    cases s
    · exact ((rows g).zeros 0).left
    exact ((rows g).zeros 0).right
  have peak (g : Fin m) (j : Fin k) := (rows g).turns j
  have hv (g : Fin m) (j : Fin k) :
      (clock g j δ ε (z g j) : ℝ) = graph g j δ ε (z g j) :=
    value (high w (peak g j)).1.le (high w (peak g j)).2.1
  have coord (g : Fin m) : StrictMono (location g δ) :=
    fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h w.scale) _
  refine ⟨{
    p := sites m k δ
    q := charges m k δ ε
    key := key m
    x := fun g s => along g δ (pick a b g s)
    z := fun g j => along g δ (z g j)
    t := fun g j => clock g j δ ε (z g j)
    distinct := distinct w.scale w.narrow m k
    plane := fun i => plane i δ
    positive := positive w.scale w.lift
    keys := keys m k
    starts := ?_
    positions := ?_
    times := ?_
    early := fun g j => (hv g j).trans_lt (high w (peak g j)).2.2
    order := ?_
    startRay := fun g s j => ray (room w g j (inSeg g s)) j
    endRay := fun g j i => ray (room w g j (peak g j).mem) i
    same := fun g j => record w (peak g j)
    hits := ?_ }⟩
  · rintro ⟨g,s⟩ ⟨h,t⟩ eq
    have e : location g δ (pick a b g s) = location h δ (pick a b h t) :=
      congrArg (fun x : Space => x 0) eq
    have ng := (room w g 0 (inSeg g s)).near
    rw [e] at ng
    obtain rfl := separate ng (room w h 0 (inSeg h t)).near
    have same := (coord g).injective e
    have lt := ((rows g).zeros 0).low.trans ((rows g).zeros 0).high
    cases s <;> cases t <;> first | rfl | exact (lt.ne same).elim | exact (lt.ne' same).elim
  · rintro ⟨g,i⟩ ⟨h,j⟩ eq
    obtain ⟨e,l⟩ := place w (peak g i) (peak h j) (congrArg (fun x : Space => x 0) eq)
    exact Prod.ext e l
  · intro j g h eq
    exact time_injective w (peak g j) (peak h j)
      (((hv g j).symm.trans (congrArg Subtype.val eq)).trans (hv h j))
  · intro g j
    obtain ⟨l,h⟩ := (peak g j).middle (w.signs g j) ((rows g).zeros j)
    exact ⟨coord g l,coord g h⟩
  intro g j s
  have h := TwinReach.both w (peak g j) ((rows g).zeros j)
  cases s
  · exact h.1
  exact h.2

theorem family (m k : ℕ) [NeZero k] (ht : 0 < τ) : Nonempty (Family m k τ) := by
  obtain ⟨r,ε,δ,w⟩ := TwinChoice.choose m k ht
  obtain ⟨a,b,z,h⟩ := rows w
  exact choose w h

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBuild
