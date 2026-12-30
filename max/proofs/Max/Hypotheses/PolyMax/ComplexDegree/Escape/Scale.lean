import Max.Hypotheses.PolyMax.ComplexDegree.Escape.Continuity

/-! # Scaled positions and moments at an escape -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

/-- A common vanishing scale for the positions and their bilinear
squares, with at least one nonzero scaled limit. -/
structure EscapeLimit {n : ℕ} (u : Ultrafilter ℂ) (z : ℂ → Lift.Point n)
    (r : ℂ → ℂ) (x : V) (w : ℂ) : Prop where
  nz : x ≠ 0 ∨ w ≠ 0
  small : Tendsto r u (𝓝 0)
  vector : Tendsto (fun t => r t • pos (z t)) u (𝓝 x)
  scalar : Tendsto (fun t => r t * square (pos (z t))) u (𝓝 w)

namespace EscapeLimit

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}
  {r b : ℂ → ℂ} {x : V} {w : ℂ} {f : Fin n → ℂ}

theorem null (d : EscapeLimit u z r x w) : square x = 0 := by
  have lim := d.small.mul d.scalar
  rw [zero_mul] at lim
  refine tendsto_nhds_unique_of_eventuallyEq (lim_square d.vector) lim ?_
  exact Eventually.of_forall fun t => by dsimp only; rw [square_smul, sq, mul_assoc]

theorem quad_limit (d : EscapeLimit u z r x w) (v : Space) :
    Tendsto (fun t => r t * quad (pos (z t)) v) u (𝓝 (w - 2 * (x ⬝ᵥ embed v))) := by
  have lim := (d.scalar.sub ((lim_dot d.vector (embed v)).const_mul 2)).add
    (d.small.mul_const (square (embed v)))
  rw [zero_mul, add_zero] at lim
  apply lim.congr'
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [quad_eq, smul_dotProduct, smul_eq_mul]
  simp only [square, sub_dotProduct, dotProduct_sub, dotProduct_comm (embed v) (pos (z t))]
  ring

theorem total (d : EscapeLimit u z r x w) (h : Flow p j a u z)
    (hf : Tendsto (fun t => b t • Flow.weights j a z t) u (𝓝 f)) : ∑ i, f i = 0 := by
  have l := lim_sum hf
  have m := lim_bary p hf
  by_contra ne
  have v : (∑ i, f i) • x = (0 : ℂ) • bary p f := by
    refine tendsto_nhds_unique_of_eventuallyEq (l.smul d.vector) (d.small.smul m) ?_
    filter_upwards [h.scaled_balance b] with t ht
    rw [smul_comm, ht]
  have e : (∑ i, f i)^2 * w = 0 * square (bary p f) := by
    refine tendsto_nhds_unique_of_eventuallyEq ((l.pow 2).mul d.scalar)
      (d.small.mul (lim_square m)) ?_
    filter_upwards [h.scaled_balance b] with t ht
    rw [← ht, square_smul]
    ring
  rw [zero_smul] at v
  rw [zero_mul] at e
  exact d.nz.elim (fun hx => hx ((smul_eq_zero.mp v).resolve_left ne))
    (fun hw => hw ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ ne)))

theorem wedge (d : EscapeLimit u z r x w) (h : Flow p j a u z)
    (hf : Tendsto (fun t => b t • Flow.weights j a z t) u (𝓝 f)) (k l : Fin 3) :
    x k * bary p f l = x l * bary p f k := by
  have coord := tendsto_pi_nhds.mp d.vector
  have mom := tendsto_pi_nhds.mp (lim_bary p hf)
  refine tendsto_nhds_unique_of_eventuallyEq ((coord k).mul (mom l))
    ((coord l).mul (mom k)) ?_
  filter_upwards [h.scaled_balance b] with t ht
  rw [← ht]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end EscapeLimit

end
end Max.Hypotheses.PolyMax.ComplexDegree
