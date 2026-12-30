import Max.Hypotheses.PolyMax.Scratch.Diagonal.Fractions

/-! # Finite row spans cannot carry moving signed poles

A continuation value consists of a numerator and denominator that
represent a function on physical points and recover one specified
value at a signed observation. The denominator only needs to be
nonzero at that signed observation. A finite linear combination of
rows with such values has a value there as well.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleRows

open Finset Signs Submodule

set_option autoImplicit false
noncomputable section

theorem rows {X Y : Type*} {F : X → Y → ℝ} {k : ℕ} (fit : Separation.Fits k F) :
    ∃ d : ℕ, ∃ b : Fin d → X, ∀ x, ∃ c : Fin d → ℝ,
      ∀ y, F x y = ∑ i, c i * F (b i) y := by
  obtain ⟨m,_,u,v,h⟩ := fit
  obtain ⟨w,inRange,spans,_⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range u)
  choose b hb using inRange
  refine ⟨_,b,fun x => ?_⟩
  have mem : u x ∈ span ℝ (Set.range w) := by
    rw [spans]
    exact subset_span (Set.mem_range_self _)
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp mem
  refine ⟨c,fun y => ?_⟩
  simp only [h,hb,← hc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc ..

variable {I : Type*} [DecidableEq I] {p : I → Space} {y : Point I}
  {F G : Roots.Domain p → ℝ} {a b : ℝ}

def Value (p : I → Space) (y : Point I) (F : Roots.Domain p → ℝ) (a : ℝ) : Prop :=
  ∃ A D, Admits p A ∧ Admits p D ∧ D y ≠ 0 ∧ A y = D y * a ∧
    ∀ x, A (physical x) = D (physical x) * F x

theorem direct {A : Point I → ℝ} (h : Admits p A) :
    Value p y (fun x => A (physical x)) (A y) :=
  ⟨_,_,h,Signs.const 1,one_ne_zero,(one_mul _).symm,fun _ => (one_mul _).symm⟩

theorem of_on {P : Point I → Prop} {A : Point I → ℝ}
    (h : Fractions.On p P A) (hy : P y) (hx : ∀ x : Roots.Domain p, P (physical x)) :
    Value p y (fun x => A (physical x)) (A y) := by
  obtain ⟨N,D,n,d,e⟩ := h
  exact ⟨N,D,n,d,(e _ hy).1,(e _ hy).2,fun x => (e _ (hx x)).2⟩

theorem sub (h : Value p y F a) (g : Value p y G b) :
    Value p y (fun x => F x-G x) (a-b) := by
  obtain ⟨A,D,u,v,live,eq,rep⟩ := h
  obtain ⟨B,E,w,z,good,atY,all⟩ := g
  refine ⟨_,_,Signs.sub (Signs.mul u z) (Signs.mul v w),Signs.mul v z,
    mul_ne_zero live good,?_,fun x => ?_⟩
  · rw [eq,atY]; ring
  rw [rep,all]; ring

theorem add (h : Value p y F a) (g : Value p y G b) :
    Value p y (fun x => F x+G x) (a+b) := by
  obtain ⟨A,D,u,v,live,eq,rep⟩ := h
  obtain ⟨B,E,w,z,good,atY,all⟩ := g
  refine ⟨_,_,Signs.add (Signs.mul u z) (Signs.mul v w),Signs.mul v z,
    mul_ne_zero live good,?_,fun x => ?_⟩
  · rw [eq,atY]; ring
  rw [rep,all]; ring

theorem mul (h : Value p y F a) (g : Value p y G b) :
    Value p y (fun x => F x*G x) (a*b) := by
  obtain ⟨A,D,u,v,live,eq,rep⟩ := h
  obtain ⟨B,E,w,z,good,atY,all⟩ := g
  refine ⟨_,_,Signs.mul u w,Signs.mul v z,mul_ne_zero live good,?_,fun x => ?_⟩
  · rw [eq,atY]; ring
  rw [rep,all]; ring

theorem remove {D : Point I → ℝ} (d : Admits p D) (dy : D y ≠ 0)
    (h : Value p y (fun x => D (physical x) * F x) a) :
    Value p y F (a / D y) := by
  obtain ⟨A,B,u,v,live,eq,rep⟩ := h
  refine ⟨_,_,u,Signs.mul v d,mul_ne_zero live dy,?_,fun x => ?_⟩
  · rw [eq]; field_simp
  rw [rep,mul_assoc]

theorem total {J : Type*} (S : Finset J)
    {g : J → Roots.Domain p → ℝ} {c : J → ℝ} (h : ∀ i ∈ S, Value p y (g i) (c i)) :
    Value p y (fun x => ∑ i ∈ S, g i x) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact direct (Signs.const 0)
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact add (h _ (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem zero [Finite I] (h : Value p y F a) (z : ∀ x, F x = 0) : a = 0 := by
  obtain ⟨A,D,u,_,live,eq,rep⟩ := h
  have vanish := Signs.extend u (fun x => by rw [rep,z,mul_zero]) y
  rw [eq] at vanish
  exact (mul_eq_zero.mp vanish).resolve_left live

theorem unique [Finite I] (h : Value p y F a) (g : Value p y F b) : a = b :=
  sub_eq_zero.mp (zero (sub h g) fun _ => sub_self _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleRows
