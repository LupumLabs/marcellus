import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSpace

/-! # Arithmetic of the distance-polynomial filtration

All functions live on a common sample. Multiplication adds costs.
The degree of a finite sum is the common upper bound on term costs.
This keeps the number of summands out of the price for grouped sources.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCost

open HeightApolloniusSpace Finset

set_option autoImplicit false
noncomputable section

variable {I J A : Type*} {p : I → Space} {x : J → Space}
  {d e : ℕ} {f g : J → ℝ}

theorem enlarge (h : Cost p x d f) (le : d ≤ e) : Cost p x e f :=
  fun k u hu => mono p x (Nat.add_le_add_right le k) (h k u hu)

theorem change (h : Cost p x d f) (eq : ∀ z, f z = g z) : Cost p x d g :=
  funext eq ▸ h

theorem fixed (c : ℝ) : Cost p x d (fun _ => c) := by
  intro k u hu
  exact (stage p x (d+k)).smul_mem c (mono p x (Nat.le_add_left k d) hu)

theorem zero : Cost p x d 0 := fixed 0

theorem plus (h : Cost p x d f) (l : Cost p x d g) : Cost p x d (fun z => f z+g z) := by
  intro k u hu
  change (f+g) * u ∈ _
  rw [add_mul]
  exact add_mem (h k u hu) (l k u hu)

theorem minus (h : Cost p x d f) (l : Cost p x d g) : Cost p x d (fun z => f z-g z) := by
  intro k u hu
  change (f-g) * u ∈ _
  rw [sub_mul]
  exact sub_mem (h k u hu) (l k u hu)

theorem times (h : Cost p x d f) (l : Cost p x e g) :
    Cost p x (d+e) (fun z => f z*g z) := by
  intro k u hu
  change f * g * u ∈ _
  rw [mul_assoc,Nat.add_assoc]
  exact h _ _ (l k u hu)

theorem scale (c : ℝ) (h : Cost p x d f) : Cost p x d (fun z => c*f z) :=
  enlarge (times (fixed (d := 0) c) h) (by omega)

theorem power (h : Cost p x d f) (e : ℕ) : Cost p x (e*d) (fun z => f z ^ e) := by
  induction e with
  | zero => simpa using fixed (p := p) (x := x) (d := 0) 1
  | succ e ih =>
    rw [Nat.succ_mul]
    exact change (times ih h) fun z => (pow_succ (f z) e).symm

theorem total (s : Finset A) {F : A → J → ℝ} (h : ∀ i ∈ s, Cost p x d (F i)) :
    Cost p x d (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fixed (p := p) (x := x) (d := d) 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact plus (h _ (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem product (s : Finset A) {F : A → J → ℝ} (h : ∀ i ∈ s, Cost p x d (F i)) :
    Cost p x (s.card*d) (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fixed (p := p) (x := x) (d := 0) 1
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
    simp only [prod_insert hi]
    exact times (h _ (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCost
