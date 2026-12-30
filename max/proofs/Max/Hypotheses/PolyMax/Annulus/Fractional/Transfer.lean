import Max.Hypotheses.PolyMax.Annulus.Fractional.Path
import Max.Hypotheses.PolyMax.Annulus.Weighted

/-! # Counting positive lifts using the fractional path test -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open ComplexRoots Lift

variable {m n : ℕ} {p : Fin n → Space} {q : Fin n → ℂ}
  {J : Type} [Fintype J] {x : J → Point n} {u : Fin m → Fin n} {a T V E : ℝ}

private theorem supported (p : Fin n → Space) (u : Fin m → Fin n) (ha : 0 < a) :
    SupportedWeight p (fun z => test a (radii z ∘ u)) where
  nonneg _ := Real.rpow_nonneg (by positivity) _
  support {g t} analytic reg := by
    obtain ⟨b,hb⟩ := reg.self_of_nhds
    have supp := SupportedAt.pow_norm_sq ((analytic_weight hb u).comp analytic) ha
    refine (supp.scale (Real.rpow_nonneg (by positivity : 0 ≤ ((4:ℝ)^(m-1))⁻¹) a)).congr ?_
    refine Eventually.of_forall fun z => ?_
    simp only [Function.comp_apply,test,weight,div_eq_mul_inv]
    rw [Real.mul_rpow (sq_nonneg _) (by positivity),mul_comm]

/-- A uniform variation bound and relative change bound throughout the annulus
control any list of simple lifts on the positive sheet over the selected labels. -/
theorem positive (hn : 0 < n) (hm : 0 < m) (hu : Function.Injective u)
    (ha : 0 < a) (hT : 0 < T)
    (small : ∀ᶠ b in 𝓝 q, ∀ c, Box n b c → ∀ z, system p c z = 0 →
      Path.variation (radii z ∘ u) ≤ V ∧ change (fun i => radii z (u i)^2) ≤ E)
    (inj : Function.Injective x) (roots : ∀ j, Simple (system p q) (x j))
    (pos : ∀ j, ∃ d : Fin m → ℝ, (∀ i, 0 < d i) ∧
      radii (x j) ∘ u = fun i => (d i : ℂ)) :
    (Fintype.card J : ℝ) ≤ 2^(n-m) * (128*(n:ℝ)^3) *
      Real.exp (4 + 3*a*V/2 + m * Real.exp (-a * Real.log T) + T*E) := by
  let C := (2:ℝ)^(n-m) * 2
  let F := m * Real.exp (-a * Real.log T) + T*E
  let L := (C * Real.exp (a*V + F)) / 2^n
  have avg : ∀ᶠ b in 𝓝 q, ∀ c, Box n b c → ∀ z, system p c z = 0 →
      (∑ s, test a (radii (sign s z) ∘ u)) ≤ 2^n * L := by
    filter_upwards [small] with b hb c box z hz
    obtain ⟨v,e⟩ := hb c box z hz
    simp only [radii_sign,L,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
    rw [show C = (2:ℝ)^(n-m) * 2 from rfl,mul_assoc]
    exact (restricted hu hm (nonzero hz) ha hT).trans (by unfold F; gcongr)
  have pass := small.self_of_nhds q (Box.self q (by exact_mod_cast hn))
  have each (j : J) : Real.exp (a * (-V/2)) ≤ test a (radii (x j) ∘ u) := by
    obtain ⟨d,hd,eq⟩ := pos j
    have v := (pass _ (roots j).root).1
    rw [eq] at v ⊢
    exact le_trans (by gcongr) (lower hd ha)
  have cmp := (Finset.sum_le_sum (s := Finset.univ) fun j _ => each j).trans
    ((supported p u ha).sum_le hn (bounded p hn) (show 0 ≤ L by unfold L C; positivity)
      avg inj roots)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at cmp
  refine le_of_mul_le_mul_right (cmp.trans_eq ?_) (by positivity)
  push_cast
  unfold L C F
  rw [mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add,
    show 4 + 3*a*V/2 + m * Real.exp (-a * Real.log T) + T*E + a * (-V/2) =
      4 + (a*V + (m * Real.exp (-a * Real.log T) + T*E)) by ring]
  simp only [Real.exp_add]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
