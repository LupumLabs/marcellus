import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeJet
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeParams
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModePositive

/-! # S1 as a polynomial sign question on four bipolar rays

Each ray has a positive distance ratio and two coordinates on the unit
circle. The chart and straddling conditions are polynomial. There are
no square roots, source strengths or dual coefficients in this test.
It is equivalent over real rays or over rational rays. A zero determinant
is inconclusive at those specific rays and is omitted from the test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModePoly

open Jet Far ModeMatrix ModeRay ModeParams ModeJet ModeCanonical Exclusion

set_option autoImplicit false
noncomputable section

/-- The first eight columns, in the order of the original corner matrix. -/
def modes (a b : Ray) : Fin 8 → Two :=
  ![mono a,mono b,uniform (1,0),uniform (0,1),dip a (1,0),dip a (0,1),dip b (1,0),dip b (0,1)]

def vectors (a b : Ray) (p : Fin 2 → Ray) : I → Two :=
  Sum.elim (modes a b) (fun i => mono (p i))

variable {a b : Ray} {p : Fin 2 → Ray}

private theorem atom {u : Ray} (h : u.Valid) :
    ∃ w : ℝ, 0 < w ∧ source 0 e u.point = w • mono u :=
  ⟨_,div_pos (Real.sqrt_pos.mpr h.finite) (pow_pos h.pos 3),source_eq h⟩

private theorem deriv {u : Ray} (h : u.Valid) (v : V) :
    ∃ w : ℝ, 0 < w ∧ Dipole.dipole 0 e u.point v = w • dip u v :=
  ⟨_,div_pos (Real.sqrt_pos.mpr h.finite) (pow_pos h.pos 4),dipole_eq h v⟩

private theorem same (v : V) : ∃ w : ℝ, 0 < w ∧ uniform v = w • uniform v :=
  ⟨1,one_pos,(one_smul ℝ _).symm⟩

theorem scale (ha : a.Valid) (hb : b.Valid) (hp : ∀ i, (p i).Valid) :
    Bad (ModeSign.columns a.point b.point 0 e (Ray.point ∘ p)) ModeExact.target ↔
      Bad (vectors a b p) ModeExact.target := by
  have h (i : I) : ∃ w : ℝ, 0 < w ∧
      ModeSign.columns a.point b.point 0 e (Ray.point ∘ p) i = w • vectors a b p i := by
    rcases i with i | i
    · fin_cases i
      exacts [atom ha,atom hb,same (1,0),same (0,1),deriv ha (1,0),deriv ha (0,1),
        deriv hb (1,0),deriv hb (0,1)]
    exact atom (hp i)
  choose w pos eq using h
  exact ModePositive.rescale pos eq

/-- Open polynomial sign condition, with a choice of allowed inputs.
The linear algebra is performed over the reals in both versions. -/
def Criterion (allowed : Ray → Prop) : Prop :=
  ∀ a b : Ray, a.Valid → b.Valid → allowed a → allowed b → Straddles a b →
    ∀ p : Fin 2 → Ray, (∀ i, (p i).Valid) → (∀ i, allowed (p i)) →
      ¬Bad (vectors a b p) ModeExact.target

theorem necessary (h : Separates) (allowed : Ray → Prop) : Criterion allowed := by
  intro a b ha hb _ _ str p hp _ bad
  obtain ⟨ne,opp⟩ := (side ha hb).mp str
  have f := ModeSign.fails ne opp (p := Ray.point ∘ p) (fun i => (hp i).away)
    ((scale ha hb hp).mpr bad)
  exact f.fail (h _ _ _ _ ne opp)

theorem sufficient (h : Criterion Ray.Rat) : Separates := by
  apply canonical_iff.mpr
  intro a b ab opp ha hb p hp bad
  obtain ⟨va,ea⟩ := recover ha.1 ha.2.1
  obtain ⟨vb,eb⟩ := recover hb.1 hb.2.1
  let P := params ∘ p
  have vp (i) : (P i).Valid := (recover (hp i).1 (hp i).2.1).1
  have ep : Ray.point ∘ P = p := funext fun i => (recover (hp i).1 (hp i).2.1).2
  have str : Straddles (params a) (params b) :=
    (side va vb).mpr (by rw [ea,eb]; exact ⟨ab,opp⟩)
  refine h _ _ va vb (rational ha.2.2) (rational hb.2.2) str P vp
    (fun i => rational (hp i).2.2) ((scale va vb vp).mp ?_)
  rwa [ea,eb,ep]

theorem rational_iff : Separates ↔ Criterion Ray.Rat :=
  ⟨fun h => necessary h _,sufficient⟩

theorem real_iff : Separates ↔ Criterion (fun _ => True) := by
  refine ⟨fun h => necessary h _,?_⟩
  intro h
  exact sufficient fun a b ha hb _ _ str p hp _ =>
    h a b ha hb trivial trivial str p hp (fun _ => trivial)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModePoly
