import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorSigned
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightTail

/-! # An integer projection separating observations across the sign cube

A label consists of a signing and an off-site point. The signed distances
track the signing even at an equilibrium shared by different sheets.
The projection coefficients cost at most 8n+20 bits on the full locus
of regular roots. No distinct-site hypothesis is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLabels

open Electrostatics LiftNormalizer LiftCleared Finset
open LiftInteger (sites charges)

set_option autoImplicit false
noncomputable section

abbrev Label (n : ℕ) := Sheet.Signs n × Space

def bits (n : ℕ) := 8*n+20

variable {n : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {t : Finset (Label n)}

def Regular (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (z : Label n) :=
  Nondegenerate (sites a) (Sheet.charges (charges q) z.1) z.2

def data (a : Fin n → Fin 3 → ℤ) (z : Label n) :=
  vector z.2 (Sheet.distance (sites a) z.1 z.2)

def imageValue (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (c : Axis n → ℕ) (z : Label n) :=
  projected a q c z.1 z.2

theorem injective (reg : ∀ z ∈ t, Regular a q z) :
    Set.InjOn (data a) (t : Set (Label n)) := by
  rintro ⟨s, x⟩ hx ⟨u, y⟩ _ eq
  have off : ∀ i, x ≠ sites a i := (reg _ hx).1.1
  have same : x = y := by ext j; exact congrFun eq (.inl j)
  subst y
  have r : Sheet.distance (sites a) s x = Sheet.distance (sites a) u x :=
    funext fun i => congrFun eq (.inr i)
  have h := Sheet.recover (s := s) (t := u) (y := x) off (by rw [Sheet.encode, Sheet.encode, r])
  exact Prod.ext h.1 rfl

theorem count (reg : ∀ z ∈ t, Regular a q z) :
    t.card ≤ 2^n * 8^(3+n) := by
  classical
  let E (s : Sheet.Signs n) :=
    isolatedLocus (sites a) (Sheet.charges (charges q) s)
  have finite (s) : (E s).Finite := (isolated_equilibria_finite _ _).1
  let S (s : Sheet.Signs n) := (finite s).toFinset.image (Prod.mk s)
  have sub : t ⊆ univ.biUnion S := by
    rintro ⟨s,x⟩ hx
    refine mem_biUnion.mpr ⟨s, mem_univ _, mem_image.mpr ⟨x, (finite s).mem_toFinset.mpr ?_, rfl⟩⟩
    exact HeightTail.subset (s := {x}) (fun y hy => by
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact reg _ hx) (Set.mem_singleton _)
  have size (s) : (S s).card ≤ 8^(3+n) := by
    have h := (isolated_equilibria_finite (sites a) (Sheet.charges (charges q) s)).2
    rw [Fintype.card_fin] at h
    exact card_image_le.trans ((Set.ncard_eq_toFinset_card _ (finite s)).symm.trans_le h)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa [Sheet.Signs] using sum_le_sum (s := univ) fun i _ => size i

theorem overhead (reg : ∀ z ∈ t, Regular a q z) : (t.card+1)^2 ≤ 2^bits n := by
  have one : 1 ≤ (2:ℕ)^n * 8^(3+n) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h := count reg
  refine (Nat.pow_le_pow_left (show t.card+1 ≤ 2^n*8^(3+n)*2 by omega) 2).trans_eq ?_
  rw [show (8 : ℕ) = 2^3 by decide, ← pow_mul, ← pow_add, ← pow_succ, ← pow_mul]
  congr 1
  unfold bits
  ring

theorem separate (live : ∃ i, q i ≠ 0) (reg : ∀ z ∈ t, Regular a q z) :
    ∃ c : Axis n → ℕ, (∀ j, c j ≤ 2 ^ bits n) ∧
      Set.InjOn (imageValue a q c) (t : Set (Label n)) ∧
      ∀ z ∈ t, imageValue a q c z ≠ 0 := by
  have ne (z : Label n) (hz : z ∈ t) : base a q z.1 z.2 ≠ 0 := by
    have h := reg z hz
    unfold Regular at h
    exact base_ne (a := a) (q := q) (s := z.1) (x := z.2) live h
  obtain ⟨c, bd, inj, nz⟩ := FloorProject.separate (s := t) (x := data a)
    (f := fun z => base a q z.1 z.2) (injective reg) ne
  unfold imageValue projected factor
  exact ⟨c, fun j => (bd j).trans (overhead reg), inj, nz⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLabels
