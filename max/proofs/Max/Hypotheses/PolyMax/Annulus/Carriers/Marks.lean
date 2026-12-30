import Max.Hypotheses.PolyMax.Annulus.Path.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # Counting changes in sign along a list of polynomial charts -/

namespace Max.Hypotheses.PolyMax.Annulus.Carriers

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Polynomial Finset Path
open scoped Classical

variable {n r D : ℕ}

/-- The extra point at the end of each chart pays for a change of chart. -/
abbrev Key (r : ℕ) := Fin r ×ₗ WithTop ℝ

def key (i : Fin r) (t : ℝ) : Key r := toLex (i,↑t)

private def marks (P : Fin r → ℝ[X]) : Finset (Key r) :=
  Finset.univ.biUnion fun i => insert (toLex (i,⊤)) ((P i).roots.toFinset.image (key i))

private theorem card {P : Fin r → ℝ[X]} (hP : ∀ i, (P i).natDegree ≤ D) :
    (marks P).card ≤ r * (D+1) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j : Fin r, (D+1) := by
      apply sum_le_sum
      intro i _
      exact (card_insert_le ..).trans (Nat.add_le_add_right
        (card_image_le.trans ((P i).roots.toFinset_card_le.trans
          ((P i).card_roots'.trans (hP i)))) _)
    _ = _ := by simp

private theorem between {P : ℝ[X]} {x y : ℝ} (le : x ≤ y)
    (nx : P.eval x ≠ 0) (ny : P.eval y ≠ 0)
    (cut : ¬ (0 < P.eval x ↔ 0 < P.eval y)) :
    ∃ z ∈ P.roots.toFinset, z ∈ Set.Ioo x y := by
  have ne : P ≠ 0 := by intro eq; simp [eq] at nx
  have hit : (0:ℝ) ∈ (fun t => P.eval t) '' Set.Ioo x y := by
    rcases lt_or_gt_of_ne nx with hx|hx
    · have hy : 0 < P.eval y := lt_of_le_of_ne
        (not_lt.mp (fun neg => cut (iff_of_false hx.not_gt neg.not_gt))) ny.symm
      exact intermediate_value_Ioo le P.continuous.continuousOn ⟨hx,hy⟩
    have hy : P.eval y < 0 := lt_of_le_of_ne
      (not_lt.mp (fun pos => cut (iff_of_true hx pos))) ny
    exact intermediate_value_Ioo' le P.continuous.continuousOn ⟨hy,hx⟩
  obtain ⟨z,hz,eq⟩ := hit
  exact ⟨z,Multiset.mem_toFinset.mpr ((mem_roots ne).mpr eq),hz⟩

private theorem witness {P : Fin r → ℝ[X]} {i j : Fin r} {x y : ℝ}
    (le : key i x ≤ key j y) (nx : (P i).eval x ≠ 0) (ny : (P j).eval y ≠ 0)
    (cut : ¬ (0 < (P i).eval x ↔ 0 < (P j).eval y)) :
    ∃ z ∈ marks P, z ∈ Set.Ioo (key i x) (key j y) := by
  rcases Prod.Lex.toLex_le_toLex.mp le with h|⟨e,h⟩
  · refine ⟨toLex (i,⊤),mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self ..⟩,?_,?_⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,WithTop.coe_lt_top _⟩)
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  change i = j at e
  subst j
  obtain ⟨z,hz,l,u⟩ := between (WithTop.coe_le_coe.mp h) nx ny cut
  refine ⟨key i z,mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_of_mem (mem_image_of_mem _ hz)⟩,?_,?_⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,WithTop.coe_lt_coe.mpr l⟩)
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,WithTop.coe_lt_coe.mpr u⟩)

/-- Sort first by chart and then by parameter. Each edge witnessing a
sign change consumes its own root or its own chart boundary. -/
theorem changes {j : Fin n → Fin r} {t : Fin n → ℝ} {P : Fin r → ℝ[X]}
    {s : Set (Fin n)} (order : Monotone (fun i => key (j i) (t i)))
    (deg : ∀ i, (P i).natDegree ≤ D) (nz : ∀ i, (P (j i)).eval (t i) ≠ 0)
    (sign : ∀ i, i ∈ s ↔ 0 < (P (j i)).eval (t i)) :
    crossings s ≤ r * (D+1) := by
  let E := Finset.univ.filter fun i => ¬ (src i ∈ s ↔ dst i ∈ s)
  let u (i : Fin n) := key (j i) (t i)
  have hit (i : E) : ∃ z ∈ marks P, z ∈ Set.Ioo (u (src i.val)) (u (dst i.val)) := by
    apply witness (order (show src i.val ≤ dst i.val from Fin.le_iff_val_le_val.mpr
      (Nat.le_succ _))) (nz _) (nz _)
    simpa only [sign] using (Finset.mem_filter.mp i.property).2
  choose z mem pos using hit
  let f (i : E) : marks P := ⟨z i,mem i⟩
  have lt (i k : E) (h : i < k) : z i < z k := by
    have ik : dst i.val ≤ src k.val := Fin.le_iff_val_le_val.mpr h
    exact (pos i).2.trans_le ((order ik).trans (pos k).1.le)
  have inj : Function.Injective f := by
    intro i k eq
    have e : z i = z k := congrArg Subtype.val eq
    rcases lt_trichotomy i k with l|h|l
    · exact absurd e (lt i k l).ne
    · exact h
    exact absurd e.symm (lt k i l).ne
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at h
  exact h.trans (card deg)

end
end Max.Hypotheses.PolyMax.Annulus.Carriers
