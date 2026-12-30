import Max.Hypotheses.PolyMax.Annulus.Fractional.Geometry
import Max.Hypotheses.PolyMax.Annulus.Fractional.Transfer
import Max.Hypotheses.PolyMax.Annulus.Count

/-! # A two-scale count on selected labels -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Electrostatics

variable {m n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {u : Fin m ↪ Fin n} {M L : ℝ}

/-- M controls geometry on the path, L controls global distance ratios.
The power a discounts log L. The cutoff T trades geometric cost for signs. -/
def budget (n m k : ℕ) (M L a T : ℝ) :=
  2^(n-m) * (128*(n:ℝ)^3) * Real.exp (4 +
    a * (300*k * Real.log M + 7200 * Real.log L) +
    m * Real.exp (-a * Real.log T) + T * (1616*k * Real.log M + 12))

theorem regular (hn : 0 < n) (hm : 0 < m)
    (h : Controlled p q u L) (g : Geometry (p ∘ u) M) :
    ∀ᶠ w in 𝓝 p, ∀ (e : Equiv.Perm (Fin m)) (k : ℕ), QuarticOrder (w ∘ u) e k →
      ∀ {J : Type} [Fintype J] {x : J → Space}, Function.Injective x →
        (∀ j, Nondegenerate w q (x j)) → ∀ a T : ℝ, 0 < a → 0 < T →
        (Fintype.card J : ℝ) ≤ budget n m k M L a T := by
  have map : Continuous (fun w : Fin n → Space => w ∘ u) :=
    continuous_pi fun i => continuous_apply (u i)
  filter_upwards [h.nearby,(map.tendsto p).eventually g.nearby]
    with w hw gw e k ord J _ x inj reg a T ha hT
  have costs : ∀ᶠ b in 𝓝 (fun i => (q i : ℂ)), ∀ c, Box n b c →
      ∀ z, Lift.system w c z = 0 →
      Path.variation (Lift.radii z ∘ (u ∘ e)) ≤ 200*k * Real.log M + 4800 * Real.log L ∧
      change (fun i => Lift.radii z (u (e i))^2) ≤ 1616*k * Real.log M + 12 := by
    filter_upwards [h.ratios hn hw.1 hw.2] with b hb c box z hz
    have big : 1 ≤ (L^4)^200 :=
      one_le_pow₀ (one_le_pow₀ (by linarith [h.two]))
    have cmp := gw.costs hm ord (x := z ∘ Sum.inl) (r := Lift.radii z ∘ (u ∘ e))
      (fun i => Lift.squares hz (u (e i))) (fun i => Lift.nonzero hz (u (e i)))
      big (fun i j => hb c box z hz (e i) (e j))
    simp only [Real.log_pow,Function.comp_apply] at cmp ⊢
    push_cast at cmp
    constructor
    · linarith only [cmp.1]
    linarith only [cmp.2]
  have upper := positive hn hm (u.injective.comp e.injective) ha hT costs
    ((Lift.physical_injective w).comp inj) (fun j => Lift.simple (reg j).1 (reg j).2.1)
  refine (upper ?_).trans_eq ?_
  · intro j
    refine ⟨fun i => ‖x j - w (u (e i))‖,fun i =>
      norm_pos_iff.mpr (sub_ne_zero.mpr ((reg j).1.1 _)),?_⟩
    rw [Function.comp_apply,Lift.radii_physical (reg j).1]
    rfl
  unfold budget
  congr 2
  ring

/-- The displacement and ordering work simultaneously for all powers
and thresholds, including at an initially singular array. -/
theorem count :
    ∃ K : ℕ, ∀ {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
      {u : Fin m ↪ Fin n} {M L : ℝ}, 0 < m → Function.Injective p →
      Controlled p q u L → Geometry (p ∘ u) M →
      ∃ k : ℕ, k^3 ≤ K * m^2 ∧ ∀ a T : ℝ, 0 < a → 0 < T →
        ((isolatedLocus p q).ncard : ℝ) ≤ budget n m k M L a T := by
  obtain ⟨K,cross⟩ := quartic_ordering
  refine ⟨K,?_⟩
  intro n m p q u M L hm hp h g
  let j : Fin m := ⟨0,hm⟩
  have hn : 0 < n := Nat.zero_lt_of_lt (u j).isLt
  obtain ⟨d,reg,y,inj,roots⟩ := displace hp (h.active j) (regular hn hm h g)
  obtain ⟨e,k,le,ord⟩ := cross _ (OneSite.move p (u j) d ∘ u)
  letI := (isolated_equilibria_finite p q).1.fintype
  refine ⟨k,le,?_⟩
  rw [← Set.fintypeCard_eq_ncard]
  exact reg e k ord inj roots

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
