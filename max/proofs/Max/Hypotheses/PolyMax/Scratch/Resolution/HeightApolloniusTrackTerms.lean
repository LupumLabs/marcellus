import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRadius
import Max.Hypotheses.PolyMax.SignSpread.EventModel

/-! # Shared secants for the moving-charge equations

The exact residual and the cleared spatial Jacobian use the same
reciprocal fifth powers. The common denominator costs six per site.
The numerator of any entry adds at most six further degrees.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackTerms

open HeightApolloniusTrack HeightApolloniusSpace HeightApolloniusCost
open HeightApolloniusTrackRing HeightApolloniusTrackRadius
open SignSpread.EventModel

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {J : Type*} {p : Fin n → Space} {x : J → Space} {y : Space}

theorem tide (a : Space) (i j : Fin 3) :
    Plain p x y 2 (fun t => tidal t a i j) :=
  Track.sub (mul (squared a) (const (a := 0) (if i = j then 1 else 0)))
    (mul (scalar 3 (translated a i)) (translated a j))

theorem force (a b : Space) (i : Fin 3) :
    Plain p x y 5 (fun t => forceTerm t a b i) :=
  mul (squared b) (Track.sub (mul (squared a) (translated b i))
    (mul (HeightApolloniusTrackRing.inner a b) (translated a i)))

theorem jac (a b : Space) (i j : Fin 3) :
    Plain p x y 6 (fun t => jacTerm t a b i j) := by
  simp only [jacTerm,pow_two]
  exact Track.sub (mul (mul (squared a) (squared a)) (tide b i j))
    (mul (mul (squared b) (HeightApolloniusTrackRing.inner a b)) (tide a i j))

theorem field (off : ∀ i, y ≠ p i) (clear : ∀ z i, x z ≠ p i)
    (q : Fin n → ℝ) (i : Fin n) (u : Fin 3) :
    Track p x y (full p x y) (n*6+6) (fun t => residual p q i t (exactInput p t) u) := by
  apply HeightApolloniusTrackRing.sum (enlarge (denominator off clear) (Nat.le_add_right _ _))
    Finset.univ (F := fun j t => q j * (dist t (p j)^5)⁻¹ * forceTerm t (p i) (p j) u)
  intro j _
  exact (HeightApolloniusTrackRing.append (scalar (q j) (common off clear j))
    (force (p i) (p j) u)).raise (Nat.le_succ _)

theorem entry (off : ∀ i, y ≠ p i) (clear : ∀ z i, x z ≠ p i)
    (q : Fin n → ℝ) (i : Fin n) (u v : Fin 3) :
    Track p x y (full p x y) (n*6+6)
      (fun t => matrix p q i t (exactInput p t) u v) := by
  apply HeightApolloniusTrackRing.sum (enlarge (denominator off clear) (Nat.le_add_right _ _))
    Finset.univ (F := fun j t => q j * (dist t (p j)^5)⁻¹ * jacTerm t (p i) (p j) u v)
  intro j _
  exact HeightApolloniusTrackRing.append (scalar (q j) (common off clear j))
    (jac (p i) (p j) u v)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackTerms
