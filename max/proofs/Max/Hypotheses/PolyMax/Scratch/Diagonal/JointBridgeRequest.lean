import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeUnique

/-! # Requests indexed by target donor and one ordered root pair

Several source donors or coordinates can witness the same request.
They are not separate demands. Use the positive original root first,
regardless of which end supplied the ordering comparison.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeRequest

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeletePairs JointWeakDeleteMerge JointWeakDeletePolynomialContact
open JointMixedNetwork JointMixedStar JointMixedMate JointMixedLocus JointOrderReuse
open JointOrderStar JointBridgeSection JointBridgeEnd JointBridgeUnique Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

abbrev Name (n : ℕ) := Fin n × Space × Space

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j i l : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space} {e : Name n}

def asks (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (l : Fin n) (x y : Space) :=
  ∃ i ∈ users p q j T F x y, ∃ k, Agree p q i l j x k m

def requests (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) :=
  ((senders j) ×ˢ (T ×ˢ T)).filter fun e =>
    0 < jac p q e.2.1 ∧ jac p q e.2.2 < 0 ∧
      (asks p q j T F m e.1 e.2.1 e.2.2 ∨ asks p q j T F m e.1 e.2.2 e.2.1)

def missed (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) :=
  (requests p q j T F m).filter fun e => ¬Paired p q e.1 j e.2.1 e.2.2

def returns (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (e : Name n) :=
  ∃ z w, z ≠ w ∧ Through p q e.1 j e.2.1 z ∧ Through p q e.1 j e.2.2 w

theorem ordered (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (dl : Directed q l j)
    (claim : asks p q j T F m l x y) :
    JointBridgeUnique.Joined p q (merge q l j) x y ∧
    (Paired p q l j x y ∨ returns p q j (l,x,y)) := by
  obtain ⟨a,ha,k,same⟩ := claim
  obtain ⟨active,rfl⟩ := mem_filter.mp ha
  have di := JointOrderSides.direction big sub active
  have pair := (used r big sub active).1
  obtain ⟨tx,out⟩ := good.start active
  obtain ⟨_,arc,_,_,_,_,decision⟩ := JointBridgeSwitch.switch r di dl pair tx out same
  refine ⟨⟨_,full arc⟩,?_⟩
  exact decision.imp And.right And.right

theorem direct (big : Hub q j) (he : e ∈ requests p q j T F m) : Directed q e.1 j :=
  ⟨(mem_erase.mp (mem_product.mp (mem_filter.mp he).1).1).1,big _⟩

theorem physical (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (he : e ∈ requests p q j T F m) :
    JointBridgeUnique.Joined p q (merge q e.1 j) e.2.1 e.2.2 ∧
    (Paired p q e.1 j e.2.1 e.2.2 ∨ returns p q j e) := by
  rcases (mem_filter.mp he).2.2.2 with a|a
  · exact ordered r big sub good (direct big he) a
  obtain ⟨join,ok⟩ := ordered r big sub good (direct big he) a
  refine ⟨join.reverse,?_⟩
  rcases ok with pair|⟨z,w,ne,hz,hw⟩
  · exact Or.inl (JointMixedMate.reverse pair)
  exact Or.inr ⟨w,z,ne.symm,hw,hz⟩

theorem returned (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (he : e ∈ missed p q j T F m) : returns p q j e :=
  (physical r big sub good (mem_filter.mp he).1).2.resolve_left (mem_filter.mp he).2

def endsOf {n : ℕ} (e : Name n) : Finset Space := {e.2.1,e.2.2}

/-- Distinct requests to one donor use disjoint pairs of starts. -/
theorem once {f : Name n} (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (he : e ∈ requests p q j T F m) (hf : f ∈ requests p q j T F m)
    (eq : e.1 = f.1) {z} (a : z ∈ endsOf e) (b : z ∈ endsOf f) : e = f := by
  have j₁ := (physical r big sub good he).1
  have j₂ := (physical r big sub good hf).1
  rw [eq] at j₁
  obtain ⟨_,pos,neg,_⟩ := mem_filter.mp he
  obtain ⟨_,pos',neg',_⟩ := mem_filter.mp hf
  simp only [endsOf,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl
  · rcases b with e₁|e₁
    · rw [e₁] at j₁
      exact Prod.ext eq (Prod.ext e₁ (JointBridgeUnique.unique r j₁ j₂))
    exact (neg'.not_ge (e₁ ▸ pos.le)).elim
  rcases b with e₂|e₂
  · exact (neg.not_ge (e₂.symm ▸ pos'.le)).elim
  rw [e₂] at j₁
  exact Prod.ext eq (Prod.ext (JointBridgeUnique.unique r j₁.reverse j₂.reverse) e₂)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeRequest
