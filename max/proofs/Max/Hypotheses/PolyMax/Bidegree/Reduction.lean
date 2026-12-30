import Max.Hypotheses.PolyMax.Bidegree.Level
import Mathlib.Algebra.Order.Monoid.Prod

/-! # Splitting an equation into factors

At high enough bidegree it suffices to exhibit a finite spanning set
modulo all the allowed multiples of the equations. Splitting one row
f g = 0 adds the two budgets. Lift the representatives for the second
factor by multiplication by f.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open Set Filter
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {α β ι : Type}

structure Row (α β : Type) where
  d : Degree
  f : Form α β
  mem : f ∈ level α β d

namespace Row

def unit : Row α β := ⟨(0,0),1,one _⟩

def times (a b : Row α β) : Row α β :=
  ⟨a.d + b.d,a.f * b.f,mul a.mem b.mem⟩

def power (a : Row α β) (n : ℕ) : Row α β :=
  ⟨n • a.d,a.f ^ n,pow a.mem n⟩

theorem power_succ (a : Row α β) (n : ℕ) : a.power (n+1) = (a.power n).times a := by
  simp only [power,times,succ_nsmul,pow_succ]

theorem power_zero (a : Row α β) : a.power 0 = unit := by
  simp [power,unit]
  rfl

end Row

abbrev Rows (α β : Type) := Set (Row α β)

variable {a b : Row α β} {S : Rows α β} {V : Submodule ℝ (Form α β)}
    {d : Degree} {k l : ℕ}

def Contains (V : Submodule ℝ (Form α β)) (d : Degree) (S : Rows α β) : Prop :=
  ∀ a ∈ S, ∀ e, a.d + e ≤ d → ∀ g ∈ level α β e, a.f * g ∈ V

def Reduces (S : Rows α β) (k : ℕ) : Prop :=
  ∃ m : ℕ, ∀ d : Degree, m ≤ d.1 → m ≤ d.2 →
    ∃ N : Finset (Form α β), N.card ≤ k ∧
      ∀ V : Submodule ℝ (Form α β), Contains V d S → (∀ f ∈ N, f ∈ V) → level α β d ≤ V

theorem Reduces.unit (S : Rows α β) : Reduces (insert Row.unit S) 0 := by
  refine ⟨0,fun d _ _ => ⟨∅,le_rfl,fun V h _ f hf => ?_⟩⟩
  have m := h _ (mem_insert _ _) d (by change (0 : Degree) + d ≤ d; simp) f hf
  exact one_mul f ▸ m

private theorem quotient (h : Contains V (a.d + d) (insert (a.times b) S)) :
    Contains (V.comap (LinearMap.mulLeft ℝ a.f)) d (insert b S) := by
  rintro c (rfl|hc) e he g hg
  · change a.f * (c.f * g) ∈ V
    rw [← mul_assoc]
    exact h _ (mem_insert _ _) e (by
      change a.d + c.d + e ≤ _
      rw [add_assoc]
      exact add_le_add_right he _) g hg
  change a.f * (c.f * g) ∈ V
  rw [mul_left_comm]
  exact h c (mem_insert_of_mem _ hc) _ (by
    rw [add_left_comm]
    exact add_le_add_right he _) _ (mul a.mem hg)

theorem Reduces.times (left : Reduces (insert a S) k) (right : Reduces (insert b S) l) :
    Reduces (insert (a.times b) S) (k+l) := by
  classical
  obtain ⟨u,hu⟩ := left
  obtain ⟨v,hv⟩ := right
  refine ⟨u + v + a.d.1 + a.d.2,fun d h₁ h₂ => ?_⟩
  obtain ⟨F,hF,first⟩ := hu d (by omega) (by omega)
  let c := d - a.d
  have h : a.d + c = d :=
    Prod.ext (Nat.add_sub_of_le (by omega : a.d.1 ≤ d.1)) (Nat.add_sub_of_le (by omega : a.d.2 ≤ d.2))
  obtain ⟨G,hG,second⟩ := hv c (show v ≤ d.1 - a.d.1 by omega) (show v ≤ d.2 - a.d.2 by omega)
  refine ⟨F ∪ G.image (a.f * ·), (Finset.card_union_le _ _).trans
    (Nat.add_le_add hF (Finset.card_image_le.trans hG)),fun V rel all => ?_⟩
  have next : level α β c ≤ V.comap (LinearMap.mulLeft ℝ a.f) :=
    second _ (quotient (by rw [h]; exact rel)) fun g hg =>
      all _ (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hg)))
  refine first V ?_ fun f hf => all _ (Finset.mem_union.mpr (.inl hf))
  rintro r (rfl|hr) e he g hg
  · rw [← h] at he
    have le : e ≤ c := ⟨Nat.le_of_add_le_add_left he.1,Nat.le_of_add_le_add_left he.2⟩
    exact next (mono le hg)
  exact rel r (mem_insert_of_mem _ hr) e he g hg

theorem Reduces.power (r : Reduces (insert a S) k) (n : ℕ) :
    Reduces (insert (a.power n) S) (n*k) := by
  induction n with
  | zero => rw [Row.power_zero,zero_mul]; exact unit _
  | succ n ih => rw [Row.power_succ,Nat.succ_mul]; exact ih.times r

end
end Max.Hypotheses.PolyMax.Bidegree
