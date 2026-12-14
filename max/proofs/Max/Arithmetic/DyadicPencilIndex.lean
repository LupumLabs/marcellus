import Max.Arithmetic.DyadicPencilColumns
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!. Compare the integral index to the ideal of all square minors,
then compute the two endpoint indices inside the common lattice. -/

namespace Max.Arithmetic.DyadicPencil

open Module Submodule Matrix Finset

set_option autoImplicit false

noncomputable section

section Index

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- This statement includes deficient rank. In that case the quotient has
infinite cardinality, so its natural cardinal is zero, as are all the minors. -/
theorem index_iff (N : Submodule ℤ (I → ℤ)) (d : ℤ) :
    d ∣ (Nat.card ((I → ℤ) ⧸ N) : ℤ) ↔
      ∀ v : I → I → ℤ, (∀ i, v i ∈ N) → d ∣ (Matrix.of v).det := by
  classical
  by_cases hr : finrank ℤ N = finrank ℤ (I → ℤ)
  · let b := smithNormalFormBotBasis (Pi.basisFun ℤ I) hr
    have he := natAbs_det_basis_change (Pi.basisFun ℤ I) N b
    rw [Pi.basisFun_det_apply] at he
    rw [← he, Int.dvd_natAbs]
    constructor
    · intro hd v hv
      let w : I → N := fun i => ⟨v i, hv i⟩
      let M := Matrix.of fun i j => b.repr (w i) j
      have hm : M * Matrix.of ((↑) ∘ b) = Matrix.of v := by
        ext i j
        have heq := congrArg (fun x : N => x.val j) (b.sum_repr (w i))
        simpa only [M, mul_apply, of_apply, Function.comp_apply, Submodule.coe_sum,
          Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heq
      rw [← hm, det_mul]
      exact dvd_mul_of_dvd_right hd _
    · intro h
      exact h _ (fun i => (b i).property)
  · have hi : Infinite ((I → ℤ) ⧸ N) := not_finite_iff_infinite.mp
      (mt N.finiteQuotient_iff.mp hr)
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero]
    refine iff_of_true (dvd_zero _) ?_
    intro v hv
    suffices (Matrix.of v).det = 0 by rw [this]; exact dvd_zero _
    by_contra hn
    have hl : LinearIndependent ℤ (fun i => (⟨v i, hv i⟩ : N)) :=
      LinearIndependent.of_comp N.subtype (linearIndependent_rows_of_det_ne_zero hn)
    exact hr (le_antisymm N.finrank_le (by
      rw [finrank_pi]; exact hl.fintype_card_le_finrank))

/-- Multilinearity extends independent generating sets in each row. -/
theorem det_span {R : Type*} [CommRing R] (d : R) (F : I → Set (I → R))
    (h : ∀ A : Matrix I I R, (∀ i, A i ∈ F i) → d ∣ A.det)
    (B : Matrix I I R) (hb : ∀ i, B i ∈ span R (F i)) : d ∣ B.det := by
  suffices ∀ S : Finset I, ∀ A : Matrix I I R,
      (∀ i ∈ S, A i ∈ span R (F i)) → (∀ i ∉ S, A i ∈ F i) → d ∣ A.det from
    this univ B (fun i _ => hb i) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun A _ ha => h A fun i => ha i (notMem_empty _)
  | @insert i S hi ih =>
    intro A ha hb
    have step (v : I → R) (hv : v ∈ span R (F i)) : d ∣ (A.updateRow i v).det := by
      induction hv using span_induction with
      | mem x hx =>
        apply ih
        · intro j hj
          have hn := ne_of_mem_of_not_mem hj hi
          rw [updateRow_ne hn]
          exact ha _ (mem_insert_of_mem hj)
        · intro j hj
          by_cases hn : j = i
          · subst j; rw [updateRow_self]; exact hx
          rw [updateRow_ne hn]
          exact hb _ (by simp [hj, hn])
      | zero =>
        rw [det_eq_zero_of_row_eq_zero i (by simp)]
        exact dvd_zero _
      | add x y _ _ hx hy => rw [det_updateRow_add]; exact dvd_add hx hy
      | smul c x _ hx => rw [det_updateRow_smul]; exact dvd_mul_of_dvd_right hx c
    simpa using step _ (ha i (mem_insert_self _ _))

/-- A single span argument allows arbitrary generating sets, including the
unbounded integer grids. -/
theorem minors_iff (f : J → I → ℤ) (d : ℤ) :
    (∀ x : I → J, d ∣ (Matrix.of fun i => f (x i)).det) ↔
      d ∣ (Nat.card ((I → ℤ) ⧸ span ℤ (Set.range f)) : ℤ) := by
  rw [index_iff]
  refine ⟨fun h => ?_, fun h x => h _ (fun i => subset_span (Set.mem_range_self _))⟩
  intro v hv
  apply det_span d (fun _ => Set.range f) _ (Matrix.of v) hv
  intro A ha
  choose x hx using ha
  rw [show A = Matrix.of (fun i => f (x i)) from
    Matrix.ext fun i j => (congrFun (hx i) j).symm]
  exact h _

end Index

namespace Evaluation

variable (n : ℕ) (h : ℤ)

/-- Full preimage of a binary subspace, returned to the original coordinates. -/
def preimage (P : Submodule Binary (Q n h)) : Submodule ℤ (Space n) :=
  (P.toAddSubgroup.toIntSubmodule.comap (reduce n h)).map (lattice n h).subtype

theorem preimage_index (P : Submodule Binary (Q n h)) :
    Nat.card (Space n ⧸ preimage n h P) =
      2 ^ finrank Binary (Q n h ⧸ P) * Nat.card (Space n ⧸ lattice n h) := by
  have hl : (preimage n h P).toAddSubgroup ≤ (lattice n h).toAddSubgroup := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have eq : (preimage n h P).toAddSubgroup.relIndex (lattice n h).toAddSubgroup =
      2 ^ finrank Binary (Q n h ⧸ P) := by
    let f := (reduce n h).toAddMonoidHom
    have hf : Function.Surjective f := (relations n h).mkQ_surjective
    have hc : (preimage n h P).toAddSubgroup.comap (lattice n h).toAddSubgroup.subtype =
        P.toAddSubgroup.comap f := by
      ext v
      constructor
      · rintro ⟨x, hx, he⟩
        have : x = v := Subtype.ext he
        subst x
        exact hx
      · exact fun hv => ⟨v, hv, rfl⟩
    rw [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf, hc,
      AddSubgroup.index_comap_of_surjective _ hf]
    change Nat.card (Q n h ⧸ P) = _
    rw [Module.natCard_eq_pow_finrank (K := Binary), Nat.card_zmod]
  rw [← eq]
  exact (AddSubgroup.relIndex_mul_index hl).symm

/-- The integral presentation of the preimage retains the common value
columns and the doubles of all generators. -/
theorem preimage_le (g : ℕ → lattice n h) (N : Submodule ℤ (Space n))
    (hv : ∀ x, column n h 0 x ∈ N)
    (hd : ∀ v : lattice n h, v.val + v.val ∈ N)
    (hg : ∀ x, (g x).val ∈ N) :
    preimage n h (span Binary (Set.range fun x => reduce n h (g x))) ≤ N := by
  let L := N.comap (lattice n h).subtype
  have hL : relations n h ≤ L := by
    rw [relations, sup_le_iff, span_le, span_le, Set.range_subset_iff, Set.range_subset_iff]
    exact ⟨hv, hd⟩
  let R := AddSubgroup.toZModSubmodule 2 (L.map (reduce n h)).toAddSubgroup
  have hR : span Binary (Set.range fun x => reduce n h (g x)) ≤ R := by
    rw [span_le, Set.range_subset_iff]
    exact fun x => ⟨g x, hg x, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨w, hw, he⟩ := hR (show reduce n h v ∈ _ from hv)
  have hsub : w - v ∈ L := by
    apply hL
    apply (Quotient.mk_eq_zero (relations n h)).mp
    change reduce n h (w - v) = 0
    rw [map_sub, he, sub_self]
  have := L.sub_mem hw hsub
  rw [sub_sub_cancel] at this
  exact this

/-- The simplified generator uses only the linear term. The coupled
generator adds the quadratic term evaluated at the same abscissa. -/
def middle (b : Bool) (x : ℕ) : lattice n h :=
  if b then generator n h 1 x + generator n h 2 x else generator n h 1 x

def listColumn (b : Bool) (p : Fin 3 × ℕ) : Space n :=
  if p.1 = 0 then column n h 0 p.2 else if p.1 = 1 then (middle n h b p.2).val
  else column n h 2 p.2 + column n h 2 p.2

theorem list_span (b : Bool) :
    span ℤ (Set.range (listColumn n h b)) =
      preimage n h (span Binary (Set.range fun x => reduce n h (middle n h b x))) := by
  let N := span ℤ (Set.range (listColumn n h b))
  have hv (x : ℕ) : column n h 0 x ∈ N := subset_span ⟨(0, x), rfl⟩
  have hm (x : ℕ) : (middle n h b x).val ∈ N := subset_span ⟨(1, x), rfl⟩
  have hd (x : ℕ) : column n h 2 x + column n h 2 x ∈ N := subset_span ⟨(2, x), rfl⟩
  apply le_antisymm
  · rw [span_le, Set.range_subset_iff]
    rintro ⟨u, x⟩
    fin_cases u
    · refine ⟨generator n h 0 x, ?_, rfl⟩
      change residue n h 0 x ∈ span Binary _
      rw [residue_zero]
      exact zero_mem _
    · exact ⟨middle n h b x, subset_span (Set.mem_range_self _), rfl⟩
    · refine ⟨generator n h 2 x + generator n h 2 x, ?_, rfl⟩
      change reduce n h (_ + _) ∈ span Binary _
      rw [map_add, double_zero]
      exact zero_mem _
  · apply preimage_le _ _ _ N hv _ hm
    apply generator_induction n h (fun v => v.val + v.val ∈ N)
    · intro u x
      fin_cases u
      · exact N.add_mem (hv _) (hv _)
      · have hx := N.add_mem (hm x) (hm x)
        cases b
        · exact hx
        · change (column n h 1 x + column n h 2 x) + (column n h 1 x + column n h 2 x) ∈ N at hx
          rw [add_add_add_comm] at hx
          exact (N.add_mem_iff_left (hd _)).mp hx
      · exact hd _
    · simp
    · intro v w hv hw
      rw [Submodule.coe_add, add_add_add_comm]
      exact N.add_mem hv hw
    · intro c v hv
      rw [Submodule.coe_smul_of_tower, ← smul_add]
      exact N.smul_mem _ hv

/-- Exact integer index factorization, before taking dyadic valuations. -/
theorem list_index (b : Bool) :
    Nat.card (Space n ⧸ span ℤ (Set.range (listColumn n h b))) =
      2 ^ (if b then coupled n h else simplified n h) * Nat.card (Space n ⧸ lattice n h) := by
  rw [list_span, preimage_index]
  cases b
  · rfl
  · simp only [middle, if_true]
    rfl

end Evaluation
end

end Max.Arithmetic.DyadicPencil
