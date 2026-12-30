import Max.Hypotheses.PolyMax.Bidegree.Affine
import Max.Hypotheses.PolyMax.Bidegree.Reduction

/-! # Counting the linear systems at the leaves

If a block has too many equations, every sufficiently high degree
vanishes modulo the relations. Otherwise each block has exactly its
dimension in equations, leaving only the constants.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Filter
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β ι : Type}

variable [Fintype α] [Fintype β] {t : ι → ℝ}

def xrow (u : ℝ) : Row α β :=
  ⟨(1,0),affine left u,by rw [l1]; exact affine_mem _ _⟩

def yrow (u : ℝ) : Row α β :=
  ⟨(0,1),affine right u,by rw [r1]; exact affine_mem _ _⟩

omit [Fintype α] [Fintype β] in
private theorem step {S : Rows α β} {V : Submodule ℝ (Form α β)}
    {γ : Type} [Fintype γ] (x : γ → Form α β) (inj : Function.Injective t)
    {s : Finset ι} (size : Fintype.card γ ≤ s.card)
    {d e a : Degree} (le : a + e ≤ d) (eq : level α β a = linear x)
    (rows : ∀ i ∈ s, ∃ b ∈ S, b.d = a ∧ b.f = affine x (t i))
    (rel : Contains V d S) (prev : Fintype.card γ = s.card → level α β e ≤ V) :
    level α β (a+e) ≤ V := by
  rw [add,eq,Submodule.mul_le]
  intro f hf g hg
  let W := V.comap (LinearMap.mulRight ℝ g)
  apply affine_span x inj size W _ _ hf
  · intro eq
    change 1 * g ∈ V
    rw [one_mul]
    exact prev eq hg
  intro i hi
  obtain ⟨b,hb,rfl,h⟩ := rows i hi
  change affine x (t i) * g ∈ V
  rw [← h]
  exact rel b hb e le g hg

theorem leaves {s u : Finset ι} {S : Rows α β}
    (inj : Function.Injective t)
    (size : s.card + u.card = Fintype.card α + Fintype.card β)
    (hx : ∀ i ∈ s, xrow (t i) ∈ S) (hy : ∀ i ∈ u, yrow (t i) ∈ S) :
    Reduces S (if Fintype.card α = s.card then 1 else 0) := by
  classical
  refine ⟨1,fun d dx dy => ?_⟩
  let N : Finset (Form α β) := if Fintype.card α = s.card then {1} else ∅
  refine ⟨N,by simp [N,apply_ite Finset.card],fun V rel fixed => ?_⟩
  have X (sz : Fintype.card α ≤ s.card) {e : Degree} (le : (1,0) + e ≤ d)
      (prev : Fintype.card α = s.card → level α β e ≤ V) : level α β ((1,0) + e) ≤ V :=
    step left inj sz le l1 (fun i hi => ⟨_,hx i hi,rfl,rfl⟩) rel prev
  have Y (sz : Fintype.card β ≤ u.card) {e : Degree} (le : (0,1) + e ≤ d)
      (prev : Fintype.card β = u.card → level α β e ≤ V) : level α β ((0,1) + e) ≤ V :=
    step right inj sz le r1 (fun i hi => ⟨_,hy i hi,rfl,rfl⟩) rel prev
  rcases lt_trichotomy (Fintype.card α) s.card with lt|eq|gt
  · have h : (1,0) + (d.1-1,d.2) = d := Prod.ext (by change 1+(d.1-1) = d.1; omega)
      (Nat.zero_add _)
    exact (congrArg (level α β) h).ge.trans (X lt.le h.le fun e => (lt.ne e).elim)
  · have yeq : Fintype.card β = u.card := by omega
    suffices all : ∀ a b : ℕ, a ≤ d.1 → b ≤ d.2 → level α β (a,b) ≤ V from
      all _ _ le_rfl le_rfl
    intro a b ha hb
    induction a with
    | succ a ih =>
      rw [show (a+1,b) = (1,0)+(a,b) from Prod.ext (Nat.add_comm a 1) (Nat.zero_add b).symm]
      exact X eq.le ⟨by change 1+a ≤ _; omega, by simpa⟩ fun _ => ih (by omega)
    | zero =>
      induction b with
      | succ b ih =>
        rw [show (0,b+1) = (0,1)+(0,b) from Prod.ext rfl (Nat.add_comm b 1)]
        exact Y yeq.le ⟨ha,by change 1+b ≤ _; omega⟩ fun _ => ih (by omega)
      | zero =>
        rw [zero,Submodule.one_le]
        exact fixed _ (by simp [N,eq])
  have lt : Fintype.card β < u.card := by omega
  have h : (0,1) + (d.1,d.2-1) = d := Prod.ext (Nat.zero_add _)
    (by change 1+(d.2-1) = d.2; omega)
  exact (congrArg (level α β) h).ge.trans (Y lt.le h.le fun e => (lt.ne e).elim)

end
end Max.Hypotheses.PolyMax.Bidegree
