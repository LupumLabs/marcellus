import Max.Hypotheses.PolyMax.Annulus.Control
import Max.Hypotheses.PolyMax.Annulus.Weighted
import Max.Hypotheses.PolyMax.Annulus.Physical
import Max.Hypotheses.PolyMax.Annulus.Variation

/-! # A regular count stable under displacement of the sites -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Electrostatics

variable {m n k : ℕ} {p w : Fin n → Space} {q : Fin n → ℝ}
    {u : Fin m ↪ Fin n} {M : ℝ} {e : Equiv.Perm (Fin m)}

/-- Uniform range of squared distances on the controlled labels, before
choosing a path. All roots in the multiplicative box are covered. -/
theorem Controlled.ratios (h : Controlled p q u M) (hn : 0 < n)
    (sites : ∀ i, ‖w i‖ ≤ M^4) (mark : ∀ j, Distance.Marked w (M^4) (u j)) :
    ∀ᶠ a in 𝓝 (fun i => (q i : ℂ)), ∀ b, Box n a b → ∀ z, Lift.system w b z = 0 →
      ∀ i j, ‖Lift.radii z (u i)‖^2 ≤ (M^4)^200 * ‖Lift.radii z (u j)‖^2 := by
  have big : M ≤ M^4 := le_self_pow₀ (by linarith [h.two]) (by decide)
  filter_upwards [h.strengths hn] with a ha b box z hz i j
  obtain ⟨nz,spread⟩ := ha b box j
  exact distance_bound_marked (h.two.trans big) (h.size.trans big) sites _ (mark j)
    nz spread (x := z ∘ Sum.inl) (r := Lift.radii z)
    (Lift.squares hz) (Lift.nonzero hz) (Lift.force hz) _

private theorem small (hn : 0 < n) (hm : 0 < m) (h : Controlled p q u M)
    (sites : ∀ i, ‖w i‖ ≤ M^4) (mark : ∀ j, Distance.Marked w (M^4) (u j))
    (ord : Ordered (w ∘ u) e k) :
    ∀ᶠ a in 𝓝 (fun i => (q i : ℂ)), ∀ b, Box n a b → ∀ z, Lift.system w b z = 0 →
      Path.variation (Lift.radii z ∘ (u ∘ e)) ≤ 800 * k * Real.log M := by
  filter_upwards [h.ratios hn sites mark] with a ha b box z hz
  have le := ha b box z hz
  refine (ord.variation hm (x := z ∘ Sum.inl) (r := Lift.radii z ∘ u)
    (fun i => Lift.squares hz (u i)) (fun i => Lift.nonzero hz (u i)) le).trans_eq ?_
  rw [Real.log_pow,Real.log_pow]
  push_cast
  ring

/-- Exponential loss only on unused labels, with the path variation
absorbed by a power of the input scale. -/
def budget (n m k : ℕ) (M : ℝ) :=
  2^(n-m) * (128*(n:ℝ)^3) * Real.exp (4 + 1200*k*Real.log M)

/-- The crossing order may be chosen after the perturbation. -/
theorem Controlled.regular (h : Controlled p q u M) (hn : 0 < n) (hm : 0 < m) :
    ∀ᶠ w in 𝓝 p, ∀ (e : Equiv.Perm (Fin m)) (k : ℕ), Ordered (w ∘ u) e k →
      ∀ {J : Type} [Fintype J] {x : J → Space}, Function.Injective x →
        (∀ j, Nondegenerate w q (x j)) → (Fintype.card J : ℝ) ≤ budget n m k M := by
  filter_upwards [h.nearby] with w hw e k ord J _ x inj reg
  have upper := Lift.positive hn hm (u.injective.comp e.injective)
    (small hn hm h hw.1 hw.2 ord) ((Lift.physical_injective w).comp inj)
    (fun j => Lift.simple (reg j).1 (reg j).2.1)
  refine (upper ?_).trans_eq ?_
  · intro j
    refine ⟨fun i => ‖x j - w (u (e i))‖,fun i =>
      norm_pos_iff.mpr (sub_ne_zero.mpr ((reg j).1.1 _)),?_⟩
    rw [Function.comp_apply,Lift.radii_physical (reg j).1]
    rfl
  unfold budget
  rw [show 3*(800*(k:ℝ)*Real.log M)/2 = 1200*k*Real.log M by ring]

end
end Max.Hypotheses.PolyMax.Annulus
