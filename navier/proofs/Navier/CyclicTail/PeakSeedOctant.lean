import Navier.CyclicTail.PeakSeedHalo

/-!
# Direct indexing of the fixed orbit frame

Keep the wave nonpositive and rotate the component to zero. On a
coordinate plane the reflection stabilizer imposes one parity check.
The deleted cube and failed parity tests take no slots in the frame.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant

open Five Finset

set_option autoImplicit false

abbrev Code := ℕ × ℕ × ℕ

def key (p : Code) : Key := (![-(p.1 : ℤ), -(p.2.1 : ℤ), -(p.2.2 : ℤ)], 0)

def radius (p : Code) := max p.1 (max p.2.1 p.2.2)

def live (p : Code) : Prop :=
  2 < radius p ∧ (p.1 = 0 → p.2.2 % 2 = 1) ∧
  (p.2.1 = 0 → p.1 % 2 = 0) ∧ (p.2.2 = 0 → p.2.1 % 2 = 0)

instance (p : Code) : Decidable (live p) := by unfold live; infer_instance

abbrev Index (R : ℕ) := {p : Code // radius p ≤ R ∧ live p}

def box (R : ℕ) : Finset Code :=
  range (R + 1) ×ˢ range (R + 1) ×ˢ range (R + 1)

private theorem in_box {R : ℕ} {p : Code} : p ∈ box R ↔ radius p ≤ R := by
  simp [box, radius]

instance (R : ℕ) : Fintype (Index R) :=
  Fintype.ofFinset ((box R).filter live) (fun _ => by rw [mem_filter, in_box]; rfl)

theorem outside (R : ℕ) (p : Code) :
    outsideCube R (key p).1 ↔ R < radius p := by
  simp [outsideCube, key, radius, Fin.exists_fin_succ]

private theorem admissible (p : Code) :
    live p ↔ tail (key p).1 ∧ compatible (key p) := by
  change live p ↔ outsideCube 2 (key p).1 ∧ _
  rw [outside]
  simp only [live, compatible, key, Fin.forall_fin_succ]
  norm_num [show (0 : Fin 3) - 1 = 2 by decide,
    show (1 : Fin 3) - 1 = 0 by decide, show (2 : Fin 3) - 1 = 1 by decide]
  simp only [show ![-(p.1 : ℤ), -(p.2.1 : ℤ), -(p.2.2 : ℤ)] (2 : Fin 3) = -(p.2.2 : ℤ) from rfl,
    if_neg (by decide : (0 : Fin 3) ≠ 2)]
  omega

def code (v : Fin 3 → ℕ) : Code := (v 0, v 1, v 2)

private theorem recover (p : Code) : code (signature (key p)) = p := by
  simp [code, signature, key]

def frame (R : ℕ) : Frame (Index R) where
  rep i := key i.val
  outer i := ((admissible i.val).mp i.property.2).1
  parity i := ((admissible i.val).mp i.property.2).2
  distinct := by
    intro i j h
    exact Subtype.ext ((recover i.val).symm.trans ((congrArg code h).trans (recover j.val)))

theorem covers (R : ℕ) : (frame R).Covers R := by
  intro k hp ht hr hc
  let p := code (signature (k, 0))
  have he : key p = (-k, 0) := by
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> simp [p, code, signature, key, abs_of_nonneg, hp]
  have bound : radius p ≤ R := by
    rw [← not_lt, ← outside, he]
    simpa [outsideCube] using hr
  have ok : live p := by
    rw [admissible, he]
    refine ⟨by simpa [tail] using ht, fun i hi => ?_⟩
    simp only [Pi.neg_apply, neg_eq_zero] at hi
    have := hc i hi
    simp only [Pi.neg_apply]
    dsimp only at this
    split_ifs at * <;> omega
  refine ⟨⟨p, bound, ok⟩, ?_⟩
  change signature (key p) = _
  rw [he]
  funext i
  simp [signature]

def find (R : ℕ) (v : Fin 3 → ℕ) : Option (Index R) :=
  if h : radius (code v) ≤ R ∧ live (code v) then some ⟨code v, h⟩ else none

theorem hit {R : ℕ} (i : Index R) : find R (signature ((frame R).rep i)) = some i := by
  simp [find, frame, recover, i.property]

/-- Enumerate only the box, with no signed orbit search. -/
def foldAxis {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : M :=
  Nat.rec 0 (fun i a => a + f i) n

private theorem axis_eq {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    foldAxis n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [foldAxis]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

def total {M : Type*} [AddCommMonoid M] (R : ℕ) (f : Code → M) : M :=
  foldAxis (R+1) fun a => foldAxis (R+1) fun b => foldAxis (R+1) fun c =>
    if live (a,b,c) then f (a,b,c) else 0

theorem total_eq {M : Type*} [AddCommMonoid M] (R : ℕ) (f : Code → M) :
    total R f = ∑ i : Index R, f i.val := by
  rw [← sum_subtype ((box R).filter live) (fun p => by rw [mem_filter, in_box]) f,
    sum_filter]
  simp only [box, sum_product, total, axis_eq]

theorem dimensions : Fintype.card (Index 11) = 1502 ∧ Fintype.card (Index 15) = 3704 := by
  have count (R : ℕ) : Fintype.card (Index R) = total R (fun _ => 1 : Code → ℕ) := by
    simp [total_eq]
  rw [count, count]
  decide +kernel

end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.outside' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.outside

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.covers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.covers

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.hit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.hit

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.total_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.total_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.dimensions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.dimensions
