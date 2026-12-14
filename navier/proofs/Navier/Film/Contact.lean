import Navier.FilmSource.Funs
import Navier.Film
import Mathlib.Data.Nat.Dist

/-! The production footprint test is total on all stored coordinate words. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource

namespace Navier.SourceProofs.Film.Contact

def meaning (drop : film.Drop) : Navier.Film.Drop :=
  ⟨drop.x.val, drop.y.val, drop.volume_nl.val, drop.born.val⟩

def squaredDistance (a b : film.Drop) : Nat :=
  Nat.dist a.x.val b.x.val * Nat.dist a.x.val b.x.val +
    Nat.dist a.y.val b.y.val * Nat.dist a.y.val b.y.val

abbrev touches (a b : film.Drop) (radius : U16) : Prop :=
  squaredDistance a b ≤ radius.val * radius.val

private theorem axis_bound (a b : U16) : Nat.dist a.val b.val ≤ 65535 := by
  have ha : a.val ≤ 65535 := by scalar_tac
  have hb : b.val ≤ 65535 := by scalar_tac
  simp only [Nat.dist]
  omega

theorem squaredDistance_bound (a b : film.Drop) :
    squaredDistance a b ≤ 2 * 65535 * 65535 := by
  have hx := axis_bound a.x b.x
  have hy := axis_bound a.y b.y
  unfold squaredDistance
  nlinarith

private theorem axis_returns (a b : U16) :
    ∃ delta : U16, (if a ≥ b then a - b else b - a) = ok delta ∧
      delta.val = Nat.dist a.val b.val := by
  by_cases order : b.val ≤ a.val
  · have condition : a ≥ b := by scalar_tac
    obtain ⟨delta, called, value, _⟩ := spec_imp_exists
      (U16.sub_spec (x := a) (y := b) order)
    exact ⟨delta, by simp only [if_pos condition, called],
      value.trans (Nat.dist_eq_sub_of_le_right order).symm⟩
  · have condition : ¬ a ≥ b := by scalar_tac
    obtain ⟨delta, called, value, _⟩ := spec_imp_exists
      (U16.sub_spec (x := b) (y := a) (by omega))
    exact ⟨delta, by simp only [if_neg condition, called],
      value.trans (Nat.dist_eq_sub_of_le (by omega)).symm⟩

theorem near_eq (a b : film.Drop) (radius : U16) :
    film.near a b radius = ok (decide (touches a b radius)) := by
  obtain ⟨dx, x_eq, x_value⟩ := axis_returns a.x b.x
  obtain ⟨dy, y_eq, y_value⟩ := axis_returns a.y b.y
  let x := core.convert.num.FromU64U16.from dx
  let y := core.convert.num.FromU64U16.from dy
  let r := core.convert.num.FromU64U16.from radius
  have xv : x.val = Nat.dist a.x.val b.x.val := by
    simpa only [x, core.convert.num.FromU64U16.from_val_eq] using x_value
  have yv : y.val = Nat.dist a.y.val b.y.val := by
    simpa only [y, core.convert.num.FromU64U16.from_val_eq] using y_value
  have rv : r.val = radius.val := core.convert.num.FromU64U16.from_val_eq radius
  have xb : x.val ≤ 65535 := xv ▸ axis_bound a.x b.x
  have yb : y.val ≤ 65535 := yv ▸ axis_bound a.y b.y
  have rb : r.val ≤ 65535 := by rw [rv]; scalar_tac
  obtain ⟨xx, xx_eq, xx_value⟩ := spec_imp_exists
    (U64.mul_spec (x := x) (y := x) (by rw [U64.max_eq]; nlinarith))
  obtain ⟨yy, yy_eq, yy_value⟩ := spec_imp_exists
    (U64.mul_spec (x := y) (y := y) (by rw [U64.max_eq]; nlinarith))
  obtain ⟨sum, sum_eq, sum_value⟩ := spec_imp_exists
    (U64.add_spec (x := xx) (y := yy) (by rw [xx_value, yy_value, U64.max_eq]; nlinarith))
  obtain ⟨rr, rr_eq, rr_value⟩ := spec_imp_exists
    (U64.mul_spec (x := r) (y := r) (by rw [U64.max_eq]; nlinarith))
  unfold film.near
  simp only [x_eq, y_eq, bind_tc_ok, lift]
  change (do
    let xx ← x * x
    let yy ← y * y
    let sum ← xx + yy
    let rr ← r * r
    ok (sum ≤ rr)) = ok (decide (touches a b radius))
  simp only [xx_eq, yy_eq, sum_eq, rr_eq, bind_tc_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change sum.val ≤ rr.val ↔ touches a b radius
  simp only [sum_value, xx_value, yy_value, rr_value, xv, yv, rv,
    touches, squaredDistance]

theorem near_true_iff (a b : film.Drop) (radius : U16) :
    film.near a b radius = ok true ↔ touches a b radius := by
  rw [near_eq]
  simp

theorem boundary_included (a b : film.Drop) (radius : U16)
    (boundary : squaredDistance a b = radius.val * radius.val) :
    film.near a b radius = ok true :=
  (near_true_iff a b radius).mpr (by unfold touches; omega)

theorem near_semantics (a b : film.Drop) (radius : U16) :
    film.near a b radius = ok (Navier.Film.near radius.val (meaning a) (meaning b)) := by
  rw [near_eq]
  congr 1

end Navier.SourceProofs.Film.Contact

/-- info: 'Navier.SourceProofs.Film.Contact.squaredDistance_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Contact.squaredDistance_bound

/-- info: 'Navier.SourceProofs.Film.Contact.near_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Contact.near_eq

/-- info: 'Navier.SourceProofs.Film.Contact.near_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Contact.near_true_iff

/-- info: 'Navier.SourceProofs.Film.Contact.boundary_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Contact.boundary_included

/-- info: 'Navier.SourceProofs.Film.Contact.near_semantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Film.Contact.near_semantics
