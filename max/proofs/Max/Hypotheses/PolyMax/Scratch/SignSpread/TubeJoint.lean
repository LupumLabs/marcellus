import Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeWidth
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeInject

/-! # Companion rows shared across many physical reversals

The same subset of original starts witnesses proximity in the tube
for each label in a chosen set. The subset can depend on the start
and the label set. All terminals of the retained array are distinct
and, at any one label, their times are distinct as well.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeJoint

open Finset Cube EndMap FoldCap EventTube TubeWidth TubeInject

set_option autoImplicit false
noncomputable section


open scoped Classical
variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {L : Vertex n} {T : Finset Space}

def Together (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
    (f : Space → Fin n → Space) (e : ℕ) :=
  ∀ x ∈ T, ∀ S ⊆ L, Fits n e S.card →
    ∃ U ⊆ T, x ∈ U ∧ 2^e < U.card ∧
      ∀ i ∈ S, ∀ y ∈ U, f y i ∈ cell p q i (2^share n e S.card) (f x i)

structure Arrivals (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
    (g : Space → Fin n → unitInterval) (f : Space → Fin n → Space) (e : ℕ) : Prop where
  ends : ∀ x ∈ T, ∀ i ∈ L, Ends p q i x (g x i) (f x i)
  times : ∀ i ∈ L, Set.InjOn (fun x => g x i) ↑T
  positions : Set.InjOn (Function.uncurry f) ↑(T ×ˢ L)
  joint : Together p q L T f e

private theorem group {X Y : Type*} (f : X → Y) (U : Finset X) (x : X) (k : ℕ)
    (hx : x ∈ U) (h : k < (U.filter fun y => f y = f x).card) :
    ∃ V ⊆ U, x ∈ V ∧ k < V.card ∧ ∀ y ∈ V, f y = f x :=
  ⟨U.filter (fun y => f y = f x),filter_subset ..,mem_filter.mpr ⟨hx,rfl⟩,h,
    fun _ hy => (mem_filter.mp hy).2⟩

theorem retain :
    ∃ N : ℕ, ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {L : Vertex n}
      {T : Finset Space}, N ≤ n → 0 < n → Prepared.Data p q →
      (∀ x ∈ T, ∀ i ∈ L, ∃ t, Hits p q i t x) → Separate p q L T →
      ∀ e : ℕ, ∃ U ⊆ T, T.card ≤ U.card + 16*n^4*(2^e)^4 ∧
        ∃ g f, Arrivals p q L U g f e := by
  obtain ⟨C,bd⟩ := TubePopulation.image
  refine ⟨8*C,?_⟩
  intro n p q L T big hn data all sep e
  have get (x) (hx : x ∈ T) (i) (hi : i ∈ L) : ∃ t z, Ends p q i x t z := by
    obtain ⟨t,h⟩ := all x hx i hi
    exact ⟨t,lift h⟩
  choose! g f arrive using get
  let a := fun B i x => cell p q i B (f x i)
  have pay := price (L := L) (T := T) hn big a (fun B i hi =>
    bd (B := B) (f := fun x => f x i) (data.active i)
      (fun x hx => ⟨g x i,arrive x hx i hi⟩)) e
  let code (S : Vertex n) := TubeWords.word (a (2^share n e S.card)) S
  obtain ⟨U,sub,cost,many⟩ := Retain.retain code (subsets L e) (2^e) T
  refine ⟨U,sub,cost.trans (Nat.add_le_add_left
    ((Nat.mul_le_mul_left _ pay).trans_eq (by ring)) _),g,f,?_⟩
  refine ⟨fun x hx => arrive _ (sub hx),?_,?_,?_⟩
  · intro i hi x hx y hy eq
    change g x i = g y i at eq
    exact sep i hi _ (sub hx) _ (sub hy) (g y i)
      (eq ▸ hit (arrive _ (sub hx) i hi)) (hit (arrive _ (sub hy) i hi))
  · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    obtain ⟨ux,hi⟩ := mem_product.mp hx
    obtain ⟨uy,hj⟩ := mem_product.mp hy
    change f x i = f y j at eq
    have a := TubeInject.disjoint data sep (sub ux) (sub uy) hi (arrive x (sub ux) i hi)
      (show Ends p q j y (g y j) (f x i) from eq.symm ▸ arrive y (sub uy) j hj)
    exact Prod.ext a.1 a.2.1
  intro x hx S sub' fit
  obtain ⟨V,inc,mx,size,eqs⟩ := group (code S) U x (2^e) hx
    (many x hx S (member.mpr ⟨sub',fit⟩))
  refine ⟨V,inc,mx,size,?_⟩
  intro i hi y hy
  have uy := inc hy
  have eq := eqs y hy
  unfold code at eq
  have same := TubeWords.same eq hi
  unfold a at same
  rw [← same]
  exact mem_connectedComponentIn (inside (EventZeros.event.mp
    (arrive y (sub uy) i (sub' hi)).1).1 _)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeJoint
