import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCount
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSign

/-! # Two possible extremal starts per simultaneous chamber

Use the original retained list throughout. At every remaining
visible start the two flanking witnesses are also retained roots.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderRim

open Electrostatics SignSpread.EventModel Set JointOrderDetector JointOrderScale
open JointOrderCurve JointOrderPhysical JointOrderCoord
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q R : Fin n → ℝ}
  {T : Finset Space} {x y : Space} {k : Axis}

def below (s : Bool) (x y : ℝ) := if s then x < y else y < x

def rim (p : Fin n → Space) (q Q R : Fin n → ℝ) (k : Axis) (m : ℕ)
    (T : Finset Space) (s : Bool) :=
  T.filter fun x => Witness p q Q R k m x ∧
    ∀ y ∈ T, Witness p q Q R k m y → y ∈ connectedComponentIn (chamber p q Q R k m) x →
      ¬ below s (y k) (x k)

theorem member (live : ∃ i, q i ≠ 0) (h : Witness p q Q R k m x) :
    x ∈ chamber p q Q R k m :=
  ⟨inside live h.1 h.2.1,inside live h.1 h.2.2⟩

theorem distinct (live : ∃ i, q i ≠ 0) (a : ∃ i, (Q-q) i ≠ 0) (b : ∃ i, (R-q) i ≠ 0)
    (hx : Witness p q Q R k m x) (hy : Witness p q Q R k m y)
    (same : y ∈ connectedComponentIn (chamber p q Q R k m) x) (eq : x k = y k) : x = y := by
  have op := (opened a p k m).inter (opened b p k m)
  obtain ⟨K,sub,cp,pc,mx,my,_⟩ := bridge op (member live hx) same same
  have inc := sub.trans inter_subset_left
  have inj := (lifted live a cp pc inc mx hx.1).2.2
  exact congrArg Prod.snd (inj (start inc mx hx.1) (start inc my hy.1) eq)

theorem cost :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q R : Fin n → ℝ},
      (∃ i, q i ≠ 0) → (∃ i, (Q-q) i ≠ 0) → (∃ i, (R-q) i ≠ 0) →
      ∀ (k : Axis) (m : ℕ) (T : Finset Space) (s : Bool), (rim p q Q R k m T s).card ≤
        K*n*(m+1)^3 := by
  obtain ⟨K,cap⟩ := JointOrderCount.count
  refine ⟨K,?_⟩
  intro n _ p q Q R live a b k m T s
  apply cap live a b k m _ (fun _ hx => (Finset.mem_filter.mp hx).2.1)
  intro x hx y hy same
  obtain ⟨tx,wx,nx⟩ := Finset.mem_filter.mp hx
  obtain ⟨ty,wy,ny⟩ := Finset.mem_filter.mp hy
  have xy : y ∈ connectedComponentIn (chamber p q Q R k m) x :=
    same.symm ▸ mem_connectedComponentIn (member live wy)
  have yx : x ∈ connectedComponentIn (chamber p q Q R k m) y :=
    same ▸ mem_connectedComponentIn (member live wx)
  have u := nx _ ty wy xy
  have v := ny _ tx wx yx
  apply distinct live a b wx wy xy
  cases s <;> simp only [below,Bool.false_eq_true,if_true,if_false,not_lt] at u v <;> exact
    le_antisymm (by assumption) (by assumption)

theorem flanks (live : ∃ i, q i ≠ 0) (a : ∃ i, (Q-q) i ≠ 0) (b : ∃ i, (R-q) i ≠ 0)
    (tx : x ∈ T) (hx : Witness p q Q R k m x)
    (out : ∀ s, x ∉ rim p q Q R k m T s) :
    ∃ K ⊆ chamber p q Q R k m, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧
      ∃ l ∈ K, ∃ u ∈ K, l ∈ T ∧ u ∈ T ∧ Equilibrium p q l ∧ Equilibrium p q u ∧
        l k < x k ∧ x k < u k := by
  have seek (s) : ∃ y ∈ T, Witness p q Q R k m y ∧
      y ∈ connectedComponentIn (chamber p q Q R k m) x ∧ below s (y k) (x k) := by
    by_contra! no
    exact out s (Finset.mem_filter.mpr ⟨tx,hx,no⟩)
  obtain ⟨l,tl,wl,hl,lo⟩ := seek true
  obtain ⟨u,tu,wu,hu,hi⟩ := seek false
  have op := (opened a p k m).inter (opened b p k m)
  obtain ⟨K,sub,cp,pc,mx,ml,mu⟩ := bridge op (member live hx) hl hu
  exact ⟨K,sub,cp,pc,mx,l,ml,u,mu,tl,tu,wl.1,wu.1,lo,hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderRim
