import Max.Hypotheses.PolyMax.Annulus.Sample.Support
import Max.Hypotheses.PolyMax.Annulus.Weighted

/-! # A common geometric mean in the sign average -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open ComplexRoots Lift Fractional

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℂ}
    {a T V E : ℝ} {J : Type} [Fintype J] {x : J → Point n}

private theorem sum_signs (hn : 0 < n) (e : Equiv.Perm (Fin n)) (u : Fin m → Fin n)
    {r : Fin n → ℂ} (nz : ∀ i, r i ≠ 0) (ha : 0 < a) (hT : 0 < T) :
    ∑ s, adjusted a (Path.flip s r ∘ e) (reference u (Path.flip s r)) ≤
      2 * Real.exp (a * excess (r ∘ e) (reference u r) +
        (n * fee a T + T * change (fun i => r (e i)^2))) := by
  have eq (s : Fin n → Bool) : reference u (Path.flip s r) = reference u r := by
    simp only [reference,flip_level]
  simp_rw [eq]
  have signs := Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl Bool))
    (fun s => adjusted a (Path.flip s (r ∘ e)) (reference u r))
  exact signs.le.trans (sum_adjusted hn (fun i => nz (e i)) ha hT _)

/-- Upper excess on complex branches and lower excess on the positive
lifts suffice. Only the sampled radii need any protection from zero. -/
theorem positive (hn : 0 < n) (e : Equiv.Perm (Fin n)) (u : Fin m → Fin n)
    (ha : 0 < a) (hT : 0 < T)
    (small : ∀ᶠ b in 𝓝 q, ∀ c, Box n b c → ∀ z, system p c z = 0 →
      excess (radii z ∘ e) (reference u (radii z)) ≤ V ∧
      change (fun i => radii z (e i)^2) ≤ E)
    (inj : Function.Injective x) (roots : ∀ j, Simple (system p q) (x j))
    (low : ∀ j, -V ≤ excess (radii (x j) ∘ e) (reference u (radii (x j))))
    (pos : ∀ j, ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
      radii (x j) ∘ e = fun i => (d i : ℂ)) :
    (Fintype.card J : ℝ) ≤ 128*(n:ℝ)^3 *
      Real.exp (4 + 2*a*V + n * fee a T + (T+2*a)*E) := by
  let F := n * fee a T + T*E
  let L := 2 * Real.exp (a*V + F) / 2^n
  have avg : ∀ᶠ b in 𝓝 q, ∀ c, Box n b c → ∀ z, system p c z = 0 →
      (∑ s, adjusted a (radii (sign s z) ∘ e) (reference u (radii (sign s z)))) ≤
        2^n * L := by
    filter_upwards [small] with b hb c box z hz
    obtain ⟨v,d⟩ := hb c box z hz
    simp only [radii_sign,L,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
    exact (sum_signs hn e u (nonzero hz) ha hT).trans (by unfold F; gcongr)
  have pass := small.self_of_nhds q (Box.self q (by exact_mod_cast hn))
  have each (j : J) : Real.exp (a * (-V - 2*E)) ≤
      adjusted a (radii (x j) ∘ e) (reference u (radii (x j))) := by
    obtain ⟨d,hd,eq⟩ := pos j
    have h := (pass _ (roots j).root).2
    refine le_trans ?_ (Sample.physical ha hd eq _)
    have l := low j
    simp only [Function.comp_apply]
    gcongr
  have cmp := (Finset.sum_le_sum (s := Finset.univ) fun j _ => each j).trans
    ((support p u e ha).sum_le hn (bounded p hn) (show 0 ≤ L by unfold L; positivity)
      avg inj roots)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at cmp
  refine le_of_mul_le_mul_right (cmp.trans_eq ?_) (by positivity)
  push_cast
  unfold L F
  rw [mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add,
    show 4 + 2*a*V + n * fee a T + (T+2*a)*E + a * (-V - 2*E) =
      4 + (a*V + (n * fee a T + T*E)) by ring]
  simp only [Real.exp_add]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Annulus.Sample
