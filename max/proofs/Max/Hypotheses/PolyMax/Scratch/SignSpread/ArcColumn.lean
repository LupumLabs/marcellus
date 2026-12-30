import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcCount
import Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteThree

/-! # One rational incidence bound for the whole physical table

Column none is the starting point, and column some i is the endpoint
reached by reversing charge i. Each count is over original rows, even
though the endpoint strengths may all differ. The same inequality
holds for every subset of the rows, including each companion sample.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcColumn

open Finset Curve Polynomial DeleteWitness ArcWitness ArcCount

set_option autoImplicit false
noncomputable section


open scoped Classical

variable {n d k : ℕ} {A : Table n} {i : Fin n} {j : Option (Fin n)}
  {x : Space} {T : Finset Space} {a : Coordinates} {b : ℝ[X]}

def cols (A : Table n) := insert none (A.L.image some)

def read (A : Table n) (j : Option (Fin n)) (x : Space) :=
  match j with
  | none => x
  | some i => A.f x i

@[simp] theorem selected : some i ∈ cols A ↔ i ∈ A.L := by simp [cols]

theorem size (A : Table n) : (cols A).card ≤ n+1 := by
  simpa [add_comm] using card_le_univ (cols A)

variable [NeZero n]

theorem event (h : Hard A d) (hx : x ∈ A.T) (hi : i ∈ A.L) :
    Ordinary A.p A.q i (A.f x i) := by
  have e := h.2.2.2.2.2.1.ends x hx i hi
  obtain ⟨v,c⟩ := FoldWindow.critical e.1
  exact ⟨_,v,c,(h.1.simple i _).fold _ _ c⟩

theorem injective (h : Hard A d) (hj : j ∈ cols A) :
    Set.InjOn (read A j) (A.T : Set Space) := by
  cases j with
  | none => exact fun _ _ _ _ e => e
  | some i =>
    have hi := selected.mp hj
    intro x hx y hy eq
    have a : (x,i) ∈ A.T ×ˢ A.L := mem_product.mpr ⟨hx,hi⟩
    have b : (y,i) ∈ A.T ×ˢ A.L := mem_product.mpr ⟨hy,hi⟩
    exact congrArg Prod.fst (h.2.2.2.2.2.1.positions a b eq)

theorem count (h : Hard A d) (hj : j ∈ cols A) (sub : T ⊆ A.T)
    (ha : ∀ u, (a u).natDegree ≤ k) (hb : b.natDegree ≤ k)
    (inc : ∀ x ∈ T, read A j x ∈ chart a b) : T.card ≤ price n k := by
  cases j with
  | none =>
    have root (x) (hx : x ∈ T) := (h.2.2.2.2.2.2.2 x (sub hx)).1
    have le := count_rational (p := A.p) (q := A.q) ha hb T
      (fun _ hx => inc _ hx) (fun x hx => ⟨(root x hx).1,
        (root x hx).isolated.mono fun _ r _ e => r e.2⟩)
    rw [Fintype.card_fin] at le
    exact le.trans (max_le_max le_rfl (Nat.add_le_add (by omega)
      (Nat.mul_le_mul_right _ (by omega))))
  | some i =>
    rw [← card_image_of_injOn ((injective h hj).mono (show (T : Set Space) ⊆ A.T from sub))]
    apply rational_count (p := A.p) (q := A.q) (i := i) ha hb
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact inc _ hx
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact event h (sub hx) (selected.mp hj)

theorem line_count (h : Hard A d) (hj : j ∈ cols A) (sub : T ⊆ A.T)
    (c v : Space) (inc : ∀ x ∈ T, ∃ t : ℝ, c + t • v = read A j x) :
    T.card ≤ price n 1 := by
  obtain ⟨u,deg,eq⟩ := exists_affine_path c v
  apply count h hj sub deg (b := 1) (by simp)
  rwa [chart_one,eq]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcColumn
