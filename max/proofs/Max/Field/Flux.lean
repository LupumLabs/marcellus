import Max.Field.Energy

/-! Oriented face flux in whole quanta. The same impulse belongs to an
edge on both faces, even if that impulse was rounded. -/

namespace Max.Field.Flux

open Aeneas Aeneas.Std Result
open MaxFieldFrameSource.field.domain
open MaxFieldBoundarySource.field.grid.boundary
open Max.Field.Boundary

set_option autoImplicit false

structure Axis where
  ends : Ends
  cells : Usize
  positive : 0 < cells.val

namespace Axis

def data (a : Axis) := (a.ends, a.cells)

def Thin (a : Axis) := a.cells.val = 1 ∧ a.ends ≠ .Open

def Stored (a : Axis) := Active a.ends true a.cells.val

def difference (a : Axis) (u : ℕ → ℤ) (i : ℕ) :=
  u (top a.ends a.cells.val i) - u i

private theorem varies_exact (a : Axis) :
    ∃ b, varies a.data = ok b ∧ (b = false ↔ a.Thin) := by
  obtain ⟨e, n, pos⟩ := a
  cases e <;> by_cases h : n.val = 1 <;>
    simp [data, varies, Thin, h, UScalar.eq_equiv]

theorem omitted (n p q : Axis) :
    carries_flux n.data p.data q.data = ok false ↔
      (n.cells.val = 1 ∧ n.ends = .Conducting) ∨ p.Thin ∧ q.Thin := by
  obtain ⟨a, va, ha⟩ := p.varies_exact
  obtain ⟨b, vb, hb⟩ := q.varies_exact
  unfold data at va vb
  obtain ⟨e, k, pos⟩ := n
  have one : k.val = 1 ↔ k = 1#usize := (UScalar.eq_equiv k 1#usize).symm
  cases a <;> cases e <;> by_cases h : k = 1#usize <;>
    simp [carries_flux, data, va, vb, one, h, ← ha, ← hb]

theorem thin_zero (a : Axis) (thin : a.Thin) (u : ℕ → ℤ)
    (wall : ∀ i, ¬a.Stored i → u i = 0) {i : ℕ} (hi : i < a.cells.val) :
    a.difference u i = 0 := by
  obtain ⟨one, closed⟩ := thin
  have start : i = 0 := by omega
  cases kind : a.ends with
  | Open => exact (closed kind).elim
  | Periodic => simp [difference, kind, top, one, start]
  | Conducting =>
    have zero (j : ℕ) : u j = 0 := wall j (by simp [Stored, Active, kind, one]; omega)
    simp [difference, zero]

theorem closed_zero (a : Axis) (closed : a.ends ≠ .Open) (u : ℕ → ℤ)
    (wall : ∀ i, ¬a.Stored i → u i = 0) :
    ∑ i ∈ Finset.range a.cells.val, a.difference u i = 0 := by
  have h := closed_axis a.ends closed a.positive (fun i => (u i : ℝ))
    (fun i hi => by simp [wall i hi])
  unfold difference
  exact_mod_cast h

end Axis

/-- A section normal to n. The p difference uses the q component
and the q difference uses the p component. Omitted planes read as zero. -/
structure Section (n p q : Axis) where
  plane : ℕ
  alongQ : ℕ → ℕ → ℤ
  alongP : ℕ → ℕ → ℤ
  wallQ : ∀ i j, ¬ (n.Stored plane ∧ p.Stored i) → alongQ i j = 0
  wallP : ∀ i j, ¬ (n.Stored plane ∧ q.Stored j) → alongP i j = 0

namespace Section

variable {n p q : Axis} (s : Section n p q)

def change (i j : ℕ) :=
  p.difference (fun a => s.alongQ a j) i - q.difference (s.alongP i) j

theorem wall (missing : ¬n.Stored s.plane) (i j : ℕ) : s.change i j = 0 := by
  have hp (k : ℕ) := s.wallQ k j (fun h => missing h.1)
  have hq (k : ℕ) := s.wallP i k (fun h => missing h.1)
  simp [change, Axis.difference, hp, hq]

/-- Omitting a flux component when choosing the quantum loses no curl. -/
theorem inactive (skip : carries_flux n.data p.data q.data = ok false)
    {i j : ℕ} (hi : i < p.cells.val) (hj : j < q.cells.val) : s.change i j = 0 := by
  rcases (n.omitted p q).mp skip with ⟨one, ends⟩ | ⟨hp, hq⟩
  · apply s.wall
    simp [Axis.Stored, Active, one, ends]
    omega
  · unfold change
    rw [p.thin_zero hp _ (fun k hk => s.wallQ k j (fun h => hk h.2)) hi,
        q.thin_zero hq _ (fun k hk => s.wallP i k (fun h => hk h.2)) hj, sub_zero]

theorem closes (p q : Axis) :
    closes_flux p.ends q.ends = ok true ↔ p.ends ≠ .Open ∧ q.ends ≠ .Open := by
  cases p.ends <;> cases q.ends <;> simp [closes_flux]

/-- A closed cross section has no net change, even for a one-cell seam. -/
theorem closed (rule : closes_flux p.ends q.ends = ok true) :
    ∑ i ∈ Finset.range p.cells.val, ∑ j ∈ Finset.range q.cells.val, s.change i j = 0 := by
  obtain ⟨hp, hq⟩ := (closes p q).mp rule
  have first (j : ℕ) := p.closed_zero hp (fun i => s.alongQ i j)
    (fun i hi => s.wallQ i j (fun h => hi h.2))
  have second (i : ℕ) := q.closed_zero hq (s.alongP i)
    (fun j hj => s.wallP i j (fun h => hj h.2))
  simp only [change, Finset.sum_sub_distrib, second, sub_zero]
  rw [Finset.sum_comm]
  simp only [first, Finset.sum_const_zero]

end Section

abbrev Grid := Usize → Axis
abbrev Site := Usize → ℕ
abbrev Component := Site → ℤ

variable (g : Grid)

/-- Seam identification affects exactly one coordinate. -/
def step (a : Usize) (s : Site) :=
  Function.update s a (top (g a).ends (g a).cells.val (s a))

def delta (a : Usize) (u : Component) (s : Site) := u (step g a s) - u s

theorem commute (a b : Usize) (ne : a ≠ b) (u : Component) (s : Site) :
    delta g a (delta g b u) s = delta g b (delta g a u) s := by
  have same : step g b (step g a s) = step g a (step g b s) := by
    funext i
    by_cases ha : i = a
    · simp [step, ha, ne, ne.symm]
    by_cases hb : i = b <;> simp [step, ha, hb, ne, ne.symm]
  simp only [delta, same]
  omega

def term (u : Usize → Component) (pair : Array Usize 2#usize) :=
  delta g (pair.val[0]'(by simp)) (u (pair.val[1]'(by simp)))

/-- The two differences have exactly the orientations used by the sweep. -/
def advance (u : Usize → Component) (a : Usize) (old : Component) : Result Component := do
  let pairs ← MaxFieldEnergySource.field.grid.curl_axes a
  let first := term g u (pairs.val[0]'(by simp))
  let second := term g u (pairs.val[1]'(by simp))
  ok (fun i => old i + (first i - second i))

def net (x y z : Component) (s : Site) :=
  delta g 0#usize x s + delta g 1#usize y s + delta g 2#usize z s

/-- Net outward flux is unchanged in each cell. Taking the initial flux
zero also covers initialization from a vector potential. -/
theorem conserved (u : Usize → Component) (x y z : Component) :
    ∃ a b c, advance g u 0#usize x = ok a ∧ advance g u 1#usize y = ok b ∧
      advance g u 2#usize z = ok c ∧ net g a b c = net g x y z := by
  obtain ⟨xAxis, yAxis, zAxis⟩ := Energy.curl_axes
  simp only [advance, xAxis, yAxis, zAxis, bind_tc_ok, Energy.axes, Array.make,
    List.getElem_cons_zero, List.getElem_cons_succ, Result.ok.injEq]
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  funext i
  have xy := commute g 0#usize 1#usize (by decide) (u 2#usize) i
  have yz := commute g 1#usize 2#usize (by decide) (u 0#usize) i
  have zx := commute g 2#usize 0#usize (by decide) (u 1#usize) i
  simp only [net, term, delta, List.getElem_cons_zero, List.getElem_cons_succ] at xy yz zx ⊢
  omega

end Max.Field.Flux

/-- info: 'Max.Field.Flux.Section.inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Flux.Section.inactive

/-- info: 'Max.Field.Flux.Section.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Flux.Section.closed

/-- info: 'Max.Field.Flux.conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Flux.conserved
