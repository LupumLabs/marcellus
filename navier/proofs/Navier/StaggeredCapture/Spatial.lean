import Navier.ExactSumCapture.FaceTerms

/-! Spatial work has two different pressure references. The work
of their difference depends only on residual divergence. The applied
power also sees rounding at each face, even in a solenoidal flow. -/

namespace Navier.StaggeredCapture.Spatial

open Finset Navier.ExactSumCapture Navier.ExactSumCapture.Worker

set_option autoImplicit false
noncomputable section

variable {A C D : Type}

structure Field (A C : Type) where
  sample : A → C → ℝ
  reference : A → ℝ
  constant : A → Bool
  offset : A → ℝ

namespace Field

variable (s : Field A C) (walled : A → Bool)

/-- Spatial part charged to `force_work`. -/
def charge (a : A) (i : C) :=
  s.sample a i - if walled a then s.reference a else 0

/-- Spatial part of the push, including the combined pressure reference. -/
def net (a : A) (i : C) :=
  if walled a then (if s.constant a then 0 else s.sample a i) - s.offset a
  else s.sample a i

def shift (a : A) :=
  if walled a then (if s.constant a then 0 else s.reference a) - s.offset a else 0

/-- The field sampler need only see moving faces. -/
def Uniform (u : A → C → ℝ) : Prop :=
  ∀ a i, walled a → s.constant a → u a i ≠ 0 → s.sample a i = s.reference a

theorem split (u : A → C → ℝ) (same : s.Uniform walled u) (a : A) (i : C) :
    u a i * s.net walled a i =
      u a i * s.charge walled a i + u a i * s.shift walled a := by
  by_cases hz : u a i = 0
  · simp [hz]
  cases hw : walled a with
  | false => simp [net, charge, shift, hw]
  | true =>
    cases hc : s.constant a with
    | true => simp [net, charge, shift, hw, hc, same a i hw hc hz]
    | false =>
      simp only [net, charge, shift, hw, hc, if_true, Bool.false_eq_true, if_false]
      ring

theorem net_work [Fintype A] [Fintype C] (u : A → C → ℝ) (same : s.Uniform walled u) :
    work u (s.net walled) = work u (s.charge walled) + work u (fun a _ => s.shift walled a) := by
  simp only [work, pairing, s.split walled u same, sum_add_distrib]

end Field

/-- The exact terms of each ledger use the pressure reference of that
term. Compare them with the work of the acceleration written to the face. -/
def individual [Fintype A] [Fintype C] [Fintype D]
    (m : Mesh A C) (walled : A → Bool) (b f : A → ℝ)
    (c : C → ℝ) (neutral weight : ℝ) (u : A → C → ℝ)
    (drags : Drags D A C) (s : Field A C) : ℝ :=
  let reference := fun a => if walled a then neutral else 0
  (∑ a, m.axisLedger b c reference u weight a univ) +
    weight * work u (fun a i => (if walled a then 0 else f a) + s.charge walled a i) +
    drags.ledger u weight

variable [Fintype A] [DecidableEq A] (n : A → ℕ) [∀ a, NeZero (n a)]
  (g : A → ℝ) (walled : A → Bool) [Fintype D]
  (b f : A → ℝ) (c : Cell n → ℝ) (neutral weight : ℝ) (u : A → Cell n → ℝ)
  (drags : Drags D A (Cell n)) (s : Field A (Cell n))

def exactPush (a : A) (i : Cell n) : ℝ :=
  drive (cartesian n g) walled b f c neutral a i + drags.force u a i + s.net walled a i

/-- The correction for the two choices of reference is explicit even
on a velocity field with a nonzero projection residual. -/
theorem raw_work (spacing : ∀ a, g a ≠ 0)
    (closed : (box n g walled).Closed u) (same : s.Uniform walled u) :
    weight * work u (exactPush n g walled b f c neutral u drags s) =
      individual (cartesian n g) walled b f c neutral weight u drags s -
        weight * pairing (potential n g (s.shift walled)) ((cartesian n g).divergence u) := by
  have slope := potential_slope n g walled (s.shift walled) spacing
    (fun a h => by simp [Field.shift, h])
  have shift := (box n g walled).slope_work slope u closed
  have work0 := combined_ledger (cartesian n g) walled b f c neutral weight u drags
  unfold exactPush individual
  rw [work_add, mul_add, work0, s.net_work walled u same, shift]
  simp only [work_add]
  ring


/-- The residual from rounding the push stays visible even when
the exact face terms cancel after summing across the grid. -/
theorem applied_work (spacing : ∀ a, g a ≠ 0)
    (closed : (box n g walled).Closed u) (same : s.Uniform walled u)
    (applied : A → Cell n → ℝ) :
    let error := fun a i => applied a i - exactPush n g walled b f c neutral u drags s a i
    weight * work u applied =
      individual (cartesian n g) walled b f c neutral weight u drags s -
        weight * pairing (potential n g (s.shift walled)) ((cartesian n g).divergence u) +
        weight * work u error := by
  dsimp only
  rw [← raw_work n g walled b f c neutral weight u drags s spacing closed same,
    ← mul_add, ← work_add]
  congr 2
  funext a i
  ring

theorem solenoidal (spacing : ∀ a, g a ≠ 0)
    (closed : (box n g walled).Closed u) (same : s.Uniform walled u)
    (sol : (cartesian n g).Solenoidal u) (applied : A → Cell n → ℝ) :
    weight * work u applied =
      individual (cartesian n g) walled b f c neutral weight u drags s +
        weight * work u
          (fun a i => applied a i - exactPush n g walled b f c neutral u drags s a i) := by
  have zero : pairing (potential n g (s.shift walled)) ((cartesian n g).divergence u) = 0 := by
    simp only [pairing, show ∀ i, (cartesian n g).divergence u i = 0 from sol, mul_zero,
      Finset.sum_const_zero]
  simpa only [zero, mul_zero, sub_zero] using
    applied_work n g walled b f c neutral weight u drags s spacing closed same applied


/-- The traversal premise is just a permutation of the moving rows.
Wall-normal values at the omitted faces must be zero. -/
def rows {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
    (w : Walls m) (weight : ℝ) (u f : A → C → ℝ) : List ℝ :=
  let moving := Finset.univ.filter (fun p : A × C => w.cut p.1 p.2 = false)
  moving.toList.map fun p => weight * f p.1 p.2 * u p.1 p.2

theorem rows_sum {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
    (w : Walls m) (weight : ℝ) (u f : A → C → ℝ) (closed : w.Closed u) :
    (rows w weight u f).sum = weight * work u f := by
  classical
  unfold rows
  dsimp only
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset, sum_filter,
    Fintype.sum_prod_type, work, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [pairing, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases cut : w.cut a i with
  | false =>
    simp only [if_true]
    ac_rfl
  | true => simp [closed a i cut]

/-- The grouped, per-face scaled additions write the exact work of
a force field. No equality of work or of partial sums is assumed. -/
theorem stored_work {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
    (w : Walls m) (weight : ℝ) (u f : A → C → ℝ) (closed : w.Closed u)
    (p : Worker.Ledger) (count : p.items.length < 2^64)
    (visits : (p.items.map Worker.Work.power).Perm (rows w weight u f)) :
    ∃ r, p.run = Aeneas.Std.Result.ok r ∧ Good r ∧
      amount r / 2^4352 = weight * work u f := by
  obtain ⟨r, call, valid, _, eq⟩ := Aeneas.Std.WP.spec_imp_exists (p.ledger count)
  exact ⟨r, call, valid, eq.trans (visits.sum_eq.trans (rows_sum w weight u f closed))⟩


/-- `driven_work` uses the applied binary64 value in a triple product.
The other ledgers multiply an entire face accumulator by two words. -/
inductive Applied : Plan → List ℝ → Prop
  | zero : Applied .zero []
  | add {p xs} (prior : Applied p xs) (weight push speed : Aeneas.Std.U64)
      (finite : (Contribution.triple weight push speed).finite) :
    Applied (.product p (.triple weight push speed))
      (xs ++ [realValue weight * realValue push * realValue speed])
  | merge {p q xs ys} (left : Applied p xs) (right : Applied q ys) :
    Applied (.merge p q) (xs ++ ys)

theorem Applied.terms {p : Plan} {xs : List ℝ} (h : Applied p xs) :
    p.admitted ∧ p.smallPartials ∧ p.terms.length = xs.length ∧ p.real = xs.sum := by
  induction h with
  | zero => simp [Plan.admitted, Plan.smallPartials, Plan.terms, Plan.real]
  | add prior a b c finite ih =>
    simp only [Plan.admitted, Plan.smallPartials, Plan.terms, Plan.real,
      List.length_append, List.length_singleton, List.sum_append, List.sum_singleton]
    exact ⟨⟨ih.1, finite⟩, ih.2.1, by rw [ih.2.2.1], by rw [ih.2.2.2]; rfl⟩
  | merge left right ihl ihr =>
    simp only [Plan.admitted, Plan.smallPartials, Plan.terms, Plan.real,
      List.length_append, List.sum_append]
    exact ⟨⟨ihl.1, ihr.1⟩, ⟨ihl.2.1, ihr.2.1⟩, by rw [ihl.2.2.1, ihr.2.2.1],
      by rw [ihl.2.2.2, ihr.2.2.2]⟩

/-- Visit order, floating-point face readings and closure are boundary
inputs. Accumulation, cancellation and the pressure identity are proved. -/
theorem stored_applied (spacing : ∀ a, g a ≠ 0)
    (closed : (box n g walled).Closed u) (same : s.Uniform walled u)
    (applied : A → Cell n → ℝ) (p : Plan) (xs : List ℝ) (built : Applied p xs)
    (count : xs.length < 2^64) (visit : xs.Perm (rows (box n g walled) weight u applied)) :
    let error := fun a i => applied a i - exactPush n g walled b f c neutral u drags s a i
    ∃ r, p.run = Aeneas.Std.Result.ok r ∧ Good r ∧ amount r / 2^4352 =
      individual (cartesian n g) walled b f c neutral weight u drags s -
        weight * pairing (potential n g (s.shift walled)) ((cartesian n g).divergence u) +
        weight * work u error := by
  obtain ⟨ok, small, length, value⟩ := built.terms
  obtain ⟨w, a, run, _, valid, eq⟩ := p.ledger p ok ok small
    (by rw [length]; exact count.trans_le (by decide)) (List.Perm.refl _)
  refine ⟨(w, a), run, valid, ?_⟩
  rw [value, visit.sum_eq, rows_sum _ _ _ _ closed] at eq
  exact eq.trans (applied_work n g walled b f c neutral weight u drags s spacing closed same applied)

end

/-- info: 'Navier.StaggeredCapture.Spatial.Field.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Field.split

/-- info: 'Navier.StaggeredCapture.Spatial.Field.net_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Field.net_work

/-- info: 'Navier.StaggeredCapture.Spatial.raw_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms raw_work

/-- info: 'Navier.StaggeredCapture.Spatial.applied_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms applied_work

/-- info: 'Navier.StaggeredCapture.Spatial.solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solenoidal

/-- info: 'Navier.StaggeredCapture.Spatial.stored_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stored_work

/-- info: 'Navier.StaggeredCapture.Spatial.stored_applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stored_applied

end Navier.StaggeredCapture.Spatial
