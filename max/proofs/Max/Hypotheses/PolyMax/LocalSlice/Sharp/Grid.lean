import Max.Hypotheses.PolyMax.Realization.Modes

/-! # Two rational circles with a common pair of poles

The reflection changes the sign of coordinate one. Its fixed plane
contains the grids of equilibria constructed later.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {k : ℕ}

def mirror (x : Space) : Space := !₂[x 0, -x 1, x 2]
def exchange (x : Space) : Space := !₂[x 2, x 1, x 0]

theorem mirror_inner (x y : Space) : ⟪x, mirror y⟫ = ⟪mirror x, y⟫ := by
  simp [mirror, PiLp.inner_apply, Fin.sum_univ_succ]

theorem exchange_inner (x y : Space) : ⟪x, exchange y⟫ = ⟪exchange x, y⟫ := by
  simp [exchange, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem mirror_exchange (x : Space) : mirror (exchange x) = exchange (mirror x) := by
  ext j
  fin_cases j <;> rfl

theorem exchange_exchange (x : Space) : exchange (exchange x) = x := by
  ext j
  fin_cases j <;> rfl

theorem mirror_mirror (x : Space) : mirror (mirror x) = x := by
  ext j
  fin_cases j <;> simp [mirror]

theorem mirror_continuous : Continuous mirror := by
  apply (PiLp.continuous_toLp 2 _).comp (f := fun x : Space => ![x 0, -x 1, x 2])
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

abbrev Wing (k : ℕ) := Option (Fin k × Bool)
abbrev RingNodes (k : ℕ) := Bool ⊕ Wing k
abbrev Nodes (k : ℕ) := Bool ⊕ Wing k ⊕ Wing k

def reverseWing : Wing k → Wing k := Option.map fun u => (u.1, !u.2)

theorem reverseWing_sq : Function.Involutive (reverseWing (k := k)) := by
  rintro (_ | ⟨i,b⟩) <;> simp [reverseWing]

def reverse : RingNodes k → RingNodes k := Sum.map (!·) reverseWing

theorem reverse_sq : Function.Involutive (reverse (k := k)) := by
  rintro (b | w) <;>
    simp [reverse, show ∀ x : Wing k, reverseWing (reverseWing x) = x from reverseWing_sq]

def reflect : Nodes k → Nodes k := Sum.map (!·) (Sum.map reverseWing reverseWing)

theorem reflect_sq : Function.Involutive (reflect (k := k)) := by
  rintro (b | w | w) <;>
    simp [reflect, show ∀ x : Wing k, reverseWing (reverseWing x) = x from reverseWing_sq]

def rat : RingNodes k → ℚ
  | .inl b => if b then 1 else -1
  | .inr none => 0
  | .inr (some (i,b)) => if b then i.val+2 else -(i.val+2)

theorem rat_injective : Function.Injective (rat (k := k)) := by
  rintro (b | _ | ⟨i,b⟩) (c | _ | ⟨j,c⟩) h
  all_goals try cases b
  all_goals try cases c
  all_goals simp [rat, Fin.ext_iff] at h ⊢
  all_goals try exact h
  all_goals grind

def circle (i : RingNodes k) : Space := Modes.point 0 1 (rat i)

theorem circle_injective : Function.Injective (circle (k := k)) :=
  (Modes.point_injective (show (0 : Fin 3) ≠ 1 by decide)).comp
    (Rat.cast_injective.comp rat_injective)

theorem circle_unit (i : RingNodes k) : ‖circle i‖ = 1 := Modes.unit (by decide) _

theorem circle_rational (i : RingNodes k) (j : Fin 3) :
    ∃ r : ℚ, circle i j = (r : ℝ) := by
  refine ⟨(1+rat i^2)⁻¹ * ((if j = 0 then 1-rat i^2 else 0) +
    (if j = 1 then 2*rat i else 0)), ?_⟩
  simp only [circle, Modes.point, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  split_ifs <;> simp_all

theorem circle_reverse (i : RingNodes k) : circle (reverse i) = mirror (circle i) := by
  have e : rat (reverse i) = -rat i := by
    rcases i with (b | _ | ⟨i,b⟩)
    all_goals try cases b
    all_goals simp [reverse, reverseWing, rat]
  ext j
  fin_cases j <;> simp [mirror, circle, Modes.point, e]

theorem pole (b : Bool) : exchange (circle (k := k) (.inl b)) = circle (k := k) (.inl b) := by
  ext j
  cases b <;> fin_cases j <;> norm_num [circle, Modes.point, rat, exchange] <;> decide

theorem wing_ne (w : Wing k) : circle (.inr w) 0 ≠ 0 := by
  intro h
  have h' : 1 - (rat (.inr w) : ℝ)^2 = 0 := by
    simpa [circle, Modes.point, (by positivity : (1 + (rat (.inr w) : ℝ)^2) ≠ 0)] using h
  rcases w with (_ | ⟨i,b⟩)
  · simp [rat] at h'
  cases b <;> simp [rat] at h' <;> nlinarith [Nat.cast_nonneg (α := ℝ) i.val]

def nodes : Nodes k → Space
  | .inl b => circle (k := k) (.inl b)
  | .inr (.inl w) => circle (.inr w)
  | .inr (.inr w) => exchange (circle (.inr w))

theorem nodes_injective : Function.Injective (nodes (k := k)) := by
  have diff (u v : Wing k) : circle (.inr u) ≠ exchange (circle (.inr v)) := by
    intro h
    apply wing_ne u
    rw [h]
    exact Modes.flat 0 1 _ 2 (by decide) (by decide)
  have inv : Function.Injective exchange := Function.Involutive.injective exchange_exchange
  have left : Function.Injective (fun u : Wing k => circle (.inr u)) :=
    circle_injective.comp Sum.inr_injective
  rw [show nodes (k := k) = Sum.elim (circle (k := k) ∘ Sum.inl)
      (Sum.elim (fun u => circle (.inr u)) (fun u => exchange (circle (.inr u)))) by
        funext i
        rcases i with (_ | _ | _) <;> rfl]
  apply Function.Injective.sumElim (circle_injective.comp Sum.inl_injective)
    (left.sumElim (inv.comp left) diff)
  rintro b (u | u) h
  · exact Sum.inl_ne_inr (circle_injective h)
  have he := congrArg exchange h
  change exchange (circle (k := k) (.inl b)) = exchange (exchange (circle (.inr u))) at he
  rw [pole, exchange_exchange] at he
  exact Sum.inl_ne_inr (circle_injective he)

theorem nodes_unit (u : Nodes k) : ‖nodes u‖ = 1 := by
  rcases u with (b | w | w)
  · exact circle_unit _
  · exact circle_unit _
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, nodes, exchange_inner, exchange_exchange,
    real_inner_self_eq_norm_sq, circle_unit]

theorem nodes_rational (u : Nodes k) (j : Fin 3) : ∃ r : ℚ, nodes u j = (r : ℝ) := by
  rcases u with (b | w | w)
  · exact circle_rational _ _
  · exact circle_rational _ _
  fin_cases j
  · exact circle_rational _ 2
  · exact circle_rational _ 1
  · exact circle_rational _ 0

theorem nodes_reflect (u : Nodes k) : nodes (reflect u) = mirror (nodes u) := by
  rcases u with (b | w | w)
  · exact circle_reverse (.inl b)
  · exact circle_reverse (.inr w)
  rw [nodes, mirror_exchange, ← circle_reverse]
  rfl

end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
