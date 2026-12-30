import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Limits

/-! # Dual exclusion for actual finite planar source measures

The unit-source sign tests imply exclusion. Existence of such a certificate is a
separate proposition. No conclusion here assumes that a numerical search is exhaustive.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Exclusion

open Jet Cone Limits Module
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ} {x y a b : V} {L : Dual ℝ Two}

/-- The two points straddle the marked line, expressed without a preferred frame. -/
def Opposite (a b x y : V) : Prop :=
  ∃ u, dot u (b - a) = 0 ∧ 0 < dot u (x - a) ∧ dot u (y - a) < 0

/-- The universal certificate conjecture. This is sufficient for S1. -/
def Separates : Prop :=
  ∀ a b x y, a ≠ b → Opposite a b x y → ∃ L, Certificate x y a b L

/-- Opposite points are distinct and avoid the two marked sites. -/
theorem distinct (h : Opposite a b x y) :
    x ≠ y ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y := by
  obtain ⟨u, hz, hu, hd⟩ := h
  have ha : dot u (a - a) = 0 := by simp [dot]
  exact ⟨fun e => hu.not_ge (e.symm ▸ hd.le), fun e => hu.ne (e ▸ ha.symm),
    fun e => hd.ne (e ▸ ha), fun e => hu.ne (e ▸ hz.symm), fun e => hd.ne (e ▸ hz)⟩

/-- A certificate gives a nonnegative value on a signed finite configuration.
Even additional labels at the marked sites are allowed. -/
theorem charge_sign (c : Certificate x y a b L)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, p j ≠ a → p j ≠ b → 0 ≤ q j) :
    0 ≤ L (paired p x y q) := by
  obtain ⟨ha, hb⟩ := marked_zero c ax ay bx by'
  apply Cone.sum_nonneg
  intro j
  by_cases ja : p j = a
  · rw [ja, ha, mul_zero]
  by_cases jb : p j = b
  · rw [jb, hb, mul_zero]
  exact mul_nonneg (hq j ja jb) (c.other _ (nx j) (ny j) ja jb)

/-- No certificate can coexist with two dominant critical jets at distinct test points. -/
theorem no_dominant (c : Certificate x y a b L) (xy : x ≠ y)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, p j ≠ a → p j ≠ b → 0 ≤ q j)
    (hx : Dominant (load p x q)) (hy : Dominant (load p y q)) : False :=
  exclude (admissible xy (extend c)) (active xy (extend c) c.ne)
    (charge_sign c ax ay bx by' nx ny hq) hx hy

/-- Conditional exclusion for all coplanar source lists with any strengths at a,b.
All remaining strengths must be nonnegative. -/
theorem no_opposite (sep : Separates) (ab : a ≠ b) (opp : Opposite a b x y)
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, p j ≠ a → p j ≠ b → 0 ≤ q j)
    (hx : MaxJet (load p x q)) (hy : MaxJet (load p y q)) : False := by
  obtain ⟨L, c⟩ := sep a b x y ab opp
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  exact no_dominant c xy ax ay bx by' nx ny hq (dominant_of_max hx) (dominant_of_max hy)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Exclusion
