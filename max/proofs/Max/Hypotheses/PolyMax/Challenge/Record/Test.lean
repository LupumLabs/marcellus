import Max.Hypotheses.PolyMax.Challenge.Parity
import Max.Hypotheses.PolyMax.Challenge.Record.Transfer

/-! # Concentration at a record site count

A split of a maximizer retains its full count. Generic integer data
give nonzero total charge. The count must therefore change parity.
This supplies the strict inequality against every smaller array.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n} {δ : ℝ}

variable {τ : ℝ}

/-- The minimal-site hypothesis in R2.H2.R3. -/
def Minimal (n k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m < n → ∀ (r : Fin m → ℝ) (a : Fin m → Space),
    Function.Injective a → (∀ j, r j ≠ 0) →
    (∀ x ∈ equilibria r a, HasNondegenerateHessianAt (potential r a) x) →
    affineSpan ℝ (range a) = ⊤ → (equilibria r a).encard < (k : ℕ∞)

theorem minimal {k : ℕ} (large : maxCount n < k) : Minimal (n+1) k := by
  intro m hm lt r a inj nz reg _
  refine (le_maxCount inj nz reg).trans_lt (ENat.coe_lt_coe.mpr ?_)
  exact (maxCount_mono hm (Nat.lt_succ_iff.mp lt)).trans_lt large

/-- The n-site maximum fits inside a single component on an (n+1)-site
record, with a fixed dominant pair and arbitrarily small tolerances. -/
theorem concentrate (hn : 0 < n) (h : ℕ) (ang : 0 < δ) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ)
      (v : Fin (maxCount n) → Space) (S : Finset Space),
      Integral h a r ∧ Selection δ τ a r 0 (Fin.succ ⟨0,hn⟩) v ∧
      (S : Set Space) = equilibria r a ∧ maxCount n < S.card ∧ Minimal (n+1) S.card := by
  obtain ⟨C,pass,_⟩ := maxCount_certified h hn
  obtain ⟨y,inj,roots⟩ := pass.roots
  obtain ⟨a,r,v,int,sel⟩ := retain ⟨0,hn⟩ inj roots h ang low
  have gp := int.1
  have mass := int.2.2.1
  obtain ⟨S,all,_⟩ := regular_parity gp.injective gp.active mass gp.nondegenerate
  have keep : (maxCount n : ℕ∞) ≤ (equilibria r a).encard := by
    have sub : range v ⊆ equilibria r a :=
      range_subset_iff.mpr fun k => mem_iff.mpr (sel.roots k).1
    simpa using sel.injective.encard_range.trans (encard_mono sub)
  have large := exceeds_maxCount hn gp mass keep
  rw [← all, encard_coe_eq_coe_finsetCard, ENat.coe_lt_coe] at large
  exact ⟨a,r,v,S,int,sel,all,large,minimal large⟩

/-- Count one selection in one component on an integral full-span record. -/
def PairBound (angle level : ℕ → ℝ) (cutoff B : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (_hn : 4 ≤ n) (p : Fin n → Space) (q : Fin n → ℝ),
    Integral (cutoff n) p q → ∀ S : Finset Space,
    (S : Set Space) = equilibria q p → Minimal n S.card →
    ∀ (i j : Fin n) (m : ℕ) (y : Fin m → Space),
      (letI : NeZero n := ⟨by omega⟩
       Selection (angle n) (level n) p q i j y) → m ≤ B n

variable {angle level : ℕ → ℝ} {cutoff B : ℕ → ℕ}

theorem pairBound_of_bound (h : Bound B) : PairBound angle level cutoff B := by
  intro n hn p q int _ _ _ i j m y sel
  letI : NeZero n := ⟨by omega⟩
  have gp := int.1
  have sub : range y ⊆ equilibria q p :=
    range_subset_iff.mpr fun k => mem_iff.mpr (sel.roots k).1
  have inc := sel.injective.encard_range.trans ((encard_mono sub).trans
    (h n (by omega) _ _ gp.injective gp.active gp.regular))
  simpa using inc

theorem PairBound.shift (h : PairBound angle level cutoff B)
    (ang : ∀ m, 0 < angle m) (low : ∀ m, 0 < level m) (hn : 3 ≤ n) :
    maxCount n ≤ B (n+1) := by
  obtain ⟨a,r,v,S,int,sel,all,_,rec⟩ :=
    concentrate (n := n) (by omega) (cutoff (n+1)) (ang (n+1)) (low (n+1))
  exact h (n+1) (by omega) a r int S all rec _ _ _ v sel

theorem PairBound.power {C d : ℕ}
    (h : PairBound angle level cutoff (fun n => C*n^d))
    (ang : ∀ m, 0 < angle m) (low : ∀ m, 0 < level m) :
    Bound (fun n => (C*4^d)*n^d) := by
  rw [bound_iff_maxCount]
  intro n hn
  have le : max 3 n + 1 ≤ 4*n := by omega
  refine (maxCount_mono hn (le_max_right 3 n)).trans ((h.shift ang low (le_max_left 3 n)).trans ?_)
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le d)

/-- The degree is unchanged. Neither tolerance has a lower size bound. -/
theorem power_iff_pair (ang : ∀ m, 0 < angle m) (low : ∀ m, 0 < level m)
    (cutoff : ℕ → ℕ) (d : ℕ) :
    (∃ C : ℕ, Bound (fun n => C*n^d)) ↔
      ∃ C : ℕ, PairBound angle level cutoff (fun n => C*n^d) := by
  exact ⟨fun ⟨C,h⟩ => ⟨C,pairBound_of_bound h⟩,fun ⟨_,h⟩ => ⟨_,h.power ang low⟩⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
