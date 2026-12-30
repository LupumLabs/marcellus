import Max.Hypotheses.PolyMax.Scratch.Diagonal.Signs

/-! # Fractions of functions that continue to signed observations

A common numerator and denominator on a specified locus suffice.
A finite determinant with such entries is again a fraction. If a
signed sample makes a test nonzero and the locus can be expressed
by one nonvanishing admissible function, a physical sample passes
the test on the same locus.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Fractions

open Signs Finset
set_option autoImplicit false
noncomputable section

variable {I : Type*} [DecidableEq I] {p : I → Space}
  {P Q : Point I → Prop} {F G : Point I → ℝ}

def On (p : I → Space) (P : Point I → Prop) (F : Point I → ℝ) : Prop :=
  ∃ A D, Admits p A ∧ Admits p D ∧ ∀ x, P x → D x ≠ 0 ∧ A x = D x * F x

def Guard (p : I → Space) (P : Point I → Prop) : Prop :=
  ∃ D, Admits p D ∧ ∀ x, P x ↔ D x ≠ 0

theorem of_admits (h : Admits p F) : On p P F :=
  ⟨F,fun _ => 1,h,Signs.const 1,fun _ _ => ⟨one_ne_zero,(one_mul _).symm⟩⟩

theorem const (a : ℝ) : On p P (fun _ => a) := of_admits (Signs.const _)

theorem restrict (h : On p P F) (sub : ∀ x, Q x → P x) : On p Q F := by
  obtain ⟨A,D,a,d,e⟩ := h
  exact ⟨A,D,a,d,fun x hx => e x (sub x hx)⟩

theorem add (h : On p P F) (g : On p P G) : On p P (fun x => F x + G x) := by
  obtain ⟨A,D,a,d,e⟩ := h
  obtain ⟨B,E,b,f,l⟩ := g
  refine ⟨_,_,Signs.add (Signs.mul a f) (Signs.mul d b),Signs.mul d f,fun x hx => ?_⟩
  exact ⟨mul_ne_zero (e x hx).1 (l x hx).1,by rw [(e x hx).2,(l x hx).2]; ring⟩

theorem mul (h : On p P F) (g : On p P G) : On p P (fun x => F x * G x) := by
  obtain ⟨A,D,a,d,e⟩ := h
  obtain ⟨B,E,b,f,l⟩ := g
  refine ⟨_,_,Signs.mul a b,Signs.mul d f,fun x hx => ?_⟩
  exact ⟨mul_ne_zero (e x hx).1 (l x hx).1,by rw [(e x hx).2,(l x hx).2]; ring⟩

theorem sub (h : On p P F) (g : On p P G) : On p P (fun x => F x - G x) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using add h (mul (const (-1)) g)

theorem div (h : On p P F) (g : On p P G) (live : ∀ x, P x → G x ≠ 0) :
    On p P (fun x => F x / G x) := by
  obtain ⟨A,D,a,d,e⟩ := h
  obtain ⟨B,E,b,f,l⟩ := g
  refine ⟨_,_,Signs.mul a f,Signs.mul d b,fun x hx => ?_⟩
  have ne := live x hx
  dsimp only
  rw [(e x hx).2,(l x hx).2]
  exact ⟨mul_ne_zero (e x hx).1 (mul_ne_zero (l x hx).1 ne),by field_simp⟩

theorem pow (h : On p P F) (d : ℕ) : On p P (fun x => F x ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact const 1
  | succ d ih => simp only [pow_succ]; exact mul ih h

variable {J : Type*}

theorem sum (S : Finset J) {A : J → Point I → ℝ} (h : ∀ i ∈ S, On p P (A i)) :
    On p P (fun x => ∑ i ∈ S, A i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact add (h _ (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (S : Finset J) {A : J → Point I → ℝ} (h : ∀ i ∈ S, On p P (A i)) :
    On p P (fun x => ∏ i ∈ S, A i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const 1
  | insert i S hi ih =>
    simp only [prod_insert hi]
    exact mul (h _ (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem det [Fintype J] [DecidableEq J] {M : Point I → Matrix J J ℝ}
    (h : ∀ i j, On p P (fun x => M x i j)) : On p P (fun x => (M x).det) := by
  simp only [Matrix.det_apply]
  apply Fractions.sum
  intro σ _
  have t := Fractions.prod univ (A := fun i x => M x (σ i) i) (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · simpa [e] using t
  simpa [e] using mul (const (-1)) t

theorem all [Fintype J] {L : J → Point I → Prop} (h : ∀ i, Guard p (L i)) :
    Guard p (fun x => ∀ i, L i x) := by
  choose D a d using h
  refine ⟨_,Signs.prod univ (fun i _ => a i),fun x => ?_⟩
  simp only [prod_ne_zero_iff,mem_univ,forall_true_left,d]

theorem descend [Finite I] (guard : Guard p P) (h : On p P F) {x : Point I}
    (hx : P x) (live : F x ≠ 0) :
    ∃ y : Roots.Domain p, P (physical y) ∧ F (physical y) ≠ 0 := by
  obtain ⟨A,D,a,d,e⟩ := h
  obtain ⟨H,w,test⟩ := guard
  by_contra! bad
  have zero : ∀ y : Roots.Domain p, H (physical y) * A (physical y) = 0 := by
    intro y
    by_cases on : P (physical y)
    · rw [(e _ on).2,bad y on,mul_zero,mul_zero]
    rw [not_iff_not.mpr (test _),not_not] at on
    rw [on,zero_mul]
  have z := Signs.extend (Signs.mul w a) zero x
  rw [(e _ hx).2] at z
  exact mul_ne_zero ((test x).mp hx) (mul_ne_zero (e _ hx).1 live) z

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Fractions
