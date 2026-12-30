import Max.Hypotheses.PolyMax.Challenge.Transverse.Geometry
import Max.Hypotheses.PolyMax.Challenge.Transverse.Insertion

/-! # A one-site distinction in the transverse record test

`Test 0` is the counting hypothesis of open-math-agents R2.H2.R3.H2
for a fixed budget. `Test 1` is stronger. On an array of size n+2
it asks for a bound as soon as the count beats all arrays through
size n, even when another array of size n+1 could attain that count.

For a ratio interval and a transverse old pole, only one extra site
is needed, so `Test 0` suffices. For an absolute radius interval the
construction introduces two sites and gives `Minimal (n+1)`. If the
maximum grows by one at the intervening size, parity upgrades the same
construction to `Minimal (n+2)`.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Transverse

open Electrostatics Record Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m k lag : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {i j : Fin n} {R : ℝ} {J : Type} [Fintype J] {x : J → Space}
    {B : ℕ → ℕ} {total : ℕ∞}

def Test (lag : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
    affineSpan ℝ (range p) = ⊤ →
    ∀ (k : ℕ) (T : Finset Space), T.card = k →
      (∀ x ∈ T, x ∈ equilibria q p) → Minimal (n-lag) k →
      {x ∈ (T : Set Space) | Record.Transverse p q x}.encard ≤ B n

theorem test_of_bound (h : Bound B) : Test lag B := by
  intro n hn q p hp hq reg _ k T _ roots _
  exact (encard_mono (fun x hx => roots x hx.1)).trans (h n hn q p hp hq reg)

/-- The array has `m` sites, while the minimality predicate uses the
separate threshold `s`. Every equilibrium is included in the sample. -/
def Sample (m s k : ℕ) : Prop :=
  ∃ (a : Fin m → Space) (r : Fin m → ℝ) (S : Finset Space),
    RegularPosition a r ∧ (S : Set Space) = equilibria r a ∧ Minimal s S.card ∧
      (k : ℕ∞) ≤ {y ∈ (S : Set Space) | Record.Transverse a r y}.encard

theorem Test.count (test : Test lag B) (hm : 4 ≤ m) (h : Sample m (m-lag) k) :
    k ≤ B m := by
  obtain ⟨a,r,S,gp,all,small,mark⟩ := h
  exact ENat.coe_le_coe.mp (mark.trans (test m (by omega) r a gp.injective gp.active gp.regular
    (gp.position.span hm) _ S rfl (fun _ hx => all ▸ (show _ ∈ (S : Set Space) from hx)) small))

theorem Output.exact (h : Output (n+1) total k) (hn : 0 < n)
    (keep : (maxCount n : ℕ∞) ≤ total) : Sample (n+1) (n+1) k := by
  obtain ⟨a,r,S,gp,nz,all,le,mark⟩ := h
  have inc := keep.trans le
  rw [← encard_coe_eq_coe_finsetCard,all] at inc
  have large := exceeds_maxCount hn gp nz inc
  rw [← all,encard_coe_eq_coe_finsetCard,ENat.coe_lt_coe] at large
  exact ⟨a,r,S,gp,all,minimal large,mark⟩

theorem Output.delayed (h : Output (n+2) (total+1) k)
    (keep : (maxCount n : ℕ∞) ≤ total) : Sample (n+2) (n+1) k := by
  obtain ⟨a,r,S,gp,_,all,le,mark⟩ := h
  have inc : ((maxCount n + 1 : ℕ) : ℕ∞) ≤ S.card := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left keep 1).trans le
  exact ⟨a,r,S,gp,all,minimal (ENat.coe_le_coe.mp inc),mark⟩

/-- With an old transverse pole `i` of controlled relative distance to
a maximizing label `j`, the exact board comparison is available. -/
theorem ratio_sample (hq : ∀ a, q a ≠ 0)
    (keep : (maxCount n : ℕ∞) ≤ (nondegenerateEquilibria q p).encard)
    (inj : Function.Injective x) (roots : ∀ k, Nondegenerate p q (x k))
    (ne : j ≠ i) (big : ∀ k l, mass p q (x k) l ≤ mass p q (x k) j)
    (pos : 0 < R) (lo : ∀ k, R*‖x k-p j‖ ≤ ‖x k-p i‖)
    (hi : ∀ k, ‖x k-p i‖ ≤ 8*R*‖x k-p j‖)
    (ang : ∀ k, |⟪axis p (x k) j,x k-p i⟫| < (15/16 : ℝ)*‖x k-p i‖) :
    Sample (n+1) (n+1) (Fintype.card J) := by
  have strict (k) := ratio_target (hq j) ((roots k).1.1 j) (big k) pos (lo k) (hi k) (ang k)
  exact (split_transfer (hq i) ne inj roots strict).exact (Nat.zero_lt_of_lt i.isLt) keep

/-- The radius version needs no transverse pole in the old array.
One of two coordinate classes is prescribed here. -/
theorem radius_output (hp : Function.Injective p) (active : q j ≠ 0)
    (inj : Function.Injective x) (roots : ∀ k, Nondegenerate p q (x k))
    (big : ∀ k l, mass p q (x k) l ≤ mass p q (x k) j)
    (pos : 0 < R) (lo : ∀ k, R ≤ ‖x k-p j‖) (hi : ∀ k, ‖x k-p j‖ ≤ 8*R)
    {d : Fin 2} (small : ∀ k, |(x k-p j) d.castSucc| ≤ (3/4 : ℝ)*‖x k-p j‖) :
    Output (n+2) ((nondegenerateEquilibria q p).encard + 1) (Fintype.card J) :=
  insert_transfer hp active inj roots fun k =>
    radius_target active (big k) pos (lo k) (hi k) (small k)

/-- Either the test with one fewer comparison size, or the exact
test at a size where the intervening maximum grows by only one. -/
def RadiusTest (n : ℕ) (B : ℕ → ℕ) : Prop :=
  Test 1 B ∨ Test 0 B ∧ maxCount (n+1) ≤ maxCount n + 1

theorem RadiusTest.count (test : RadiusTest n B) (hn : 2 ≤ n)
    (keep : (maxCount n : ℕ∞) ≤ total) (out : Output (n+2) (total+1) k) :
    k ≤ B (n+2) := by
  rcases test with h|⟨h,gap⟩
  · exact h.count (by omega : 4 ≤ n+2) (out.delayed keep)
  · refine h.count (by omega : 4 ≤ n+2) (out.exact (Nat.succ_pos n) ?_)
    have le := ENat.coe_le_coe.mpr gap
    rw [Nat.cast_add,Nat.cast_one] at le
    exact le.trans (add_le_add_left keep 1)

end
end Max.Hypotheses.PolyMax.Challenge.Transverse
