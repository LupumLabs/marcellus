import Max.Hypotheses.PolyMax.Challenge.Record.Test

/-! # The mixed-sign cone step alone is equivalent to Polynomial Maxwell

R2.H2.R3.H3 of open-math-agents requires that all smaller full-span
arrays fall short of a selected finite count. The parity argument in
`Record.Test` gives that strict inequality, even compared with every
smaller array irrespective of its span.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n} {δ : ℝ}

/-- The board's mixed-sign step with an arbitrary counting budget. -/
def NarrowBound (B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
    affineSpan ℝ (range p) = ⊤ →
    ∀ (k : ℕ) (T : Finset Space), T.card = k →
      (∀ x ∈ T, x ∈ equilibria q p) → Minimal n k →
      {x ∈ (T : Set Space) | Narrow p q x}.encard ≤ B n

def H3 : Prop := ∃ C d : ℕ, NarrowBound (fun n => C * n^d)

theorem narrow_of_bound {B : ℕ → ℕ} (h : Bound B) : NarrowBound B := by
  intro n hn q p hp hq reg _ k T _ roots _
  exact (encard_mono (fun x hx => roots x hx.1)).trans (h n hn q p hp hq reg)

theorem NarrowBound.pair {B : ℕ → ℕ} (h : NarrowBound B) (cutoff : ℕ → ℕ)
    (level : ℕ → ℝ) : PairBound (fun _ => 1/1024) level cutoff B := by
  intro n hn p q int S all min i j m y sel
  letI : NeZero n := ⟨by omega⟩
  have gp := int.1
  have sub : range y ⊆ {x ∈ (S : Set Space) | Narrow p q x} := by
    refine range_subset_iff.mpr fun k => ⟨?_,?_⟩
    · rw [all]
      exact mem_iff.mpr (sel.roots k).1
    · exact (sel.pairs k).narrow (sel.roots k).1.1 le_rfl
  have count := h n (by omega) q p gp.injective gp.active gp.regular (gp.position.span hn)
    _ S rfl (fun _ hx => all ▸ (show _ ∈ (S : Set Space) from hx)) min
  simpa using sel.injective.encard_range.trans ((encard_mono sub).trans count)

/-- For any budget the only shift is one extra site, above the
three-site threshold for the split to span space. -/
theorem NarrowBound.shift {B : ℕ → ℕ} (h : NarrowBound B) (hn : 3 ≤ n) :
    maxCount n ≤ B (n+1) :=
  (h.pair (fun _ => 0) (fun _ => 1)).shift (fun _ => by norm_num) (fun _ => one_pos) hn

theorem power_iff_narrow (d : ℕ) :
    (∃ C : ℕ, Bound (fun n => C*n^d)) ↔ ∃ C : ℕ, NarrowBound (fun n => C*n^d) := by
  constructor
  · exact fun ⟨C,h⟩ => ⟨C,narrow_of_bound h⟩
  · rintro ⟨C,h⟩
    exact ⟨C*4^d,(h.pair (fun _ => 0) (fun _ => 1)).power
      (fun _ => by norm_num) (fun _ => one_pos)⟩

/-- No bound on the transverse part is required for this reduction. -/
theorem polynomial_iff : PolynomialBound ↔ H3 := by
  unfold PolynomialBound H3
  rw [exists_comm (α := ℕ),exists_comm (p := fun C d : ℕ => NarrowBound (fun n => C*n^d))]
  exact exists_congr power_iff_narrow

end
end Max.Hypotheses.PolyMax.Challenge.Record
