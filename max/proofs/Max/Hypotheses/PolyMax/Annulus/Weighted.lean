import Max.Hypotheses.PolyMax.Annulus.Degree
import Max.Hypotheses.PolyMax.Annulus.Equations
import Max.Hypotheses.PolyMax.Annulus.Subset
import Max.Hypotheses.PolyMax.Annulus.Transfer

/-! # Weighted estimates from variation on a selected path -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open ComplexRoots

namespace Lift

variable {m n : ℕ} {p : Fin n → Space} {q a : Fin n → ℂ}
  {J : Type} [Fintype J] {x : J → Point n} {u : Fin m → Fin n} {E : ℝ}

/-- A uniform bound on the simple fibers, including at zero strengths. -/
theorem bounded (p : Fin n → Space) (hn : 0 < n) :
    Bounded (system p) (2^n * (64*n^3)) := by
  intro a s sol
  have reg (j : s) : Simple (system p a) j.val := sol _ j.property
  simpa only [Fintype.card_coe] using count hn Subtype.val_injective reg

/-- No simplicity condition is imposed on the other roots of the system. -/
theorem weighted (hn : 0 < n) (hu : Function.Injective u)
    (small : ∀ᶠ a in 𝓝 q, ∀ b, Box n a b → ∀ z, system p b z = 0 →
      Path.variation (radii z ∘ u) ≤ E)
    (inj : Function.Injective x) (roots : ∀ j, Simple (system p q) (x j)) :
    ∑ j, ‖weight u (x j)‖^2 ≤
      Real.exp 4 * (2^n * (64*(n:ℝ)^3) * (2^(m-1) * Real.exp E)) := by
  have test := SupportedWeight.norm_sq (p := p) (fun _ _ h => analytic_weight h u)
  have avg : ∀ᶠ a in 𝓝 q, ∀ b, Box n a b → ∀ z, system p b z = 0 →
      (∑ s, ‖weight u (sign s z)‖^2) ≤ 2^n * (2^(m-1) * Real.exp E) := by
    filter_upwards [small] with a ha b box z hz
    simp only [weight,radii_sign]
    exact restricted_upper hu (nonzero hz) (ha b box z hz)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    test.sum_le hn (bounded p hn) (by positivity) avg inj roots

private theorem cancel (m n : ℕ) (hm : 0 < m) (mn : m ≤ n) (E : ℝ) :
    Real.exp 4 * (2^n * (64*(n:ℝ)^3) * (2^(m-1) * Real.exp E)) =
      (2^(n-m) * (128*(n:ℝ)^3) * Real.exp (4+3*E/2)) *
        (4^(m-1) * Real.exp (-E/2)) := by
  have pw : (2:ℝ)^n = 2^(n-m) * 2 * 2^(m-1) := by
    rw [← pow_succ,← pow_add,show n-m+1+(m-1) = n by omega]
  rw [pw,show (4:ℝ)^(m-1) = (2^(m-1))^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  have exp : Real.exp (4 + 3*E/2) * Real.exp (-E/2) = Real.exp 4 * Real.exp E := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1; ring
  calc
    _ = (2^(n-m) * (128*(n:ℝ)^3) * (2^(m-1))^2) * (Real.exp 4 * Real.exp E) := by ring
    _ = _ := by rw [← exp]; ring

/-- Only the chosen coordinates of the selected roots need positive radii. -/
theorem positive (hn : 0 < n) (hm : 0 < m) (hu : Function.Injective u)
    (small : ∀ᶠ a in 𝓝 q, ∀ b, Box n a b → ∀ z, system p b z = 0 →
      Path.variation (radii z ∘ u) ≤ E)
    (inj : Function.Injective x) (roots : ∀ j, Simple (system p q) (x j))
    (pos : ∀ j, ∃ d : Fin m → ℝ, (∀ i, 0 < d i) ∧
      radii (x j) ∘ u = fun i => (d i : ℂ)) :
    (Fintype.card J : ℝ) ≤ 2^(n-m) * (128*(n:ℝ)^3) * Real.exp (4+3*E/2) := by
  have mn : m ≤ n := by simpa using Fintype.card_le_of_injective u hu
  have pass := small.self_of_nhds q (Box.self q (by exact_mod_cast hn))
  have each (j : J) : 4^(m-1) * Real.exp (-E/2) ≤ ‖weight u (x j)‖^2 := by
    obtain ⟨d,hd,eq⟩ := pos j
    have le := pass _ (roots j).root
    unfold weight
    rw [eq] at le ⊢
    exact Path.lower hd le
  have cmp := (Finset.sum_le_sum (s := Finset.univ) fun j _ => each j).trans
    (weighted hn hu small inj roots)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cancel m n hm mn] at cmp
  exact le_of_mul_le_mul_right cmp (by positivity)

end Lift

end
end Max.Hypotheses.PolyMax.Annulus
