import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleBudget
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStationary

/-! # Finite tests of donor reuse in one initial region

A test specifies an incident donor, a list of r further donors and
a code from a fixed finite set. It can ask for other edges that must
still be present. At precision 10 n^l + 76 the cost of a cell is cubic
in n^l. Test every l ≤ a and 3l + r ≤ order a on the same family.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeat

open Electrostatics JointMixedNetwork JointMixedMinority JointMixedStationary
open JointMixedScales JointMixedScaleBudget
open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev Rule (n : ℕ) (B : ℕ → Type) :=
  ∀ r : ℕ, ℕ → Fin n → (Fin r → Fin n) → B r → Space → Finset (Edge n) → Prop
abbrev Key (n : ℕ) (B : ℕ → Type) (r : ℕ) :=
  Fin n × (Fin r → Fin n) × Set Space × B r
abbrev Label (n : ℕ) (B : ℕ → Type) := Σ z : ℕ × ℕ, Key n B z.2

def levels (a : ℕ) :=
  (Finset.range (a+1) ×ˢ Finset.range (order a+1)).filter fun z => 3*z.1+z.2 ≤ order a
def bits (n l : ℕ) := 10*n^l+76
def allowance (n a l r : ℕ) := n^(order a - (3*l+r))

variable {n a l r k : ℕ} {B : ℕ → Type} {p : Fin n → Space} {q : Fin n → ℝ}
  {T : Finset Space} {I : Finset (Fin n)} {j : Fin n} {F : Finset (Edge n)}

def MonotoneRule (P : Rule n B) :=
  ∀ r L i D b x, ∀ U V, U ⊆ V → P r L i D b x U → P r L i D b x V

def fee (n a : ℕ) (t : Label n B) := allowance n a t.1.1 t.1.2

variable [NeZero n]

def hit (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (P : Rule n B) (a : ℕ)
    (t : Label n B) (F : Finset (Edge n)) (e : Edge n) :=
  let L := bits n t.1.1
  t.1 ∈ levels a ∧ e.1 = t.2.1 ∧ ∃ x ∈ starts T e.2,
    x ∈ small p q L ∧ cell p q L x = t.2.2.2.1 ∧ P _ L e.1 t.2.2.1 t.2.2.2.2 x F

def cohort (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (P : Rule n B)
    (F : Finset (Edge n)) (L : ℕ) (i : Fin n) (D : Fin r → Fin n) (b : B r) (x : Space) :=
  T.filter fun y => y ∈ small p q L ∧ cell p q L y = cell p q L x ∧
    i ∈ donors T y F ∧ P r L i D b y F

structure Repeated (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (I : Finset (Fin n)) (k a : ℕ) (P : Rule n B) (F : Finset (Edge n)) : Prop
    extends AtScales p q j T I k (tests n a) F where
  copies : ∀ l ≤ a, ∀ r ≤ order a - 3*l, ∀ e ∈ F, ∀ x ∈ starts T e.2,
    ∀ (D : Fin r → Fin n) (b : B r), P r (bits n l) e.1 D b x F →
      allowance n a l r < (cohort p q T P F (bits n l) e.1 D b x).card

def cells (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (l : ℕ) :=
  (T.filter (· ∈ small p q (bits n l))).image (cell p q (bits n l))

variable [∀ r, Fintype (B r)]

def keys (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (I : Finset (Fin n))
    (B : ℕ → Type) [∀ r, Fintype (B r)] (z : ℕ × ℕ) : Finset (Key n B z.2) :=
  I ×ˢ Finset.univ ×ˢ cells p q T z.1 ×ˢ Finset.univ

def labels (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (I : Finset (Fin n))
    (B : ℕ → Type) [∀ r, Fintype (B r)] (a : ℕ) : Finset (Label n B) :=
  (levels a).sigma (keys p q T I B)

theorem cover (P : Rule n B) (a : ℕ) (t : Label n B) (e : Edge n)
    (he : e ∈ pairs p q j T I) (h : hit p q T P a t (pairs p q j T I) e) :
    t ∈ labels p q T I B a := by
  obtain ⟨sz,eq,x,hx,lo,reg,_⟩ := h
  have mem : t.2.1 ∈ I := eq ▸ (Finset.mem_sigma.mp he).1
  have base : x ∈ T := (Finset.mem_filter.mp hx).1
  exact Finset.mem_sigma.mpr ⟨sz,Finset.mem_product.mpr ⟨mem,Finset.mem_product.mpr
    ⟨Finset.mem_univ _,Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨base,lo⟩,reg⟩,Finset.mem_univ _⟩⟩⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeat
