import Max.Hypotheses.PolyMax.Annulus.Survival.Average
import Max.Hypotheses.PolyMax.Annulus.Survival.Physical
import Max.Hypotheses.PolyMax.Annulus.Survival.Anchor
import Max.Hypotheses.PolyMax.Annulus.Weighted

/-! # A regular count with one controlled label -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Lift Electrostatics

variable {n k B : ℕ} {X M : ℝ} {o : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}

/-- Each group halves the sign budget. -/
def budget (n m B : ℕ) : ℝ :=
  Real.exp 4 * (2^n * (64*(n:ℝ)^3) * ((2*(B:ℝ)+5) / 2^m))

/-- The group selection can depend on the displaced sites. -/
theorem Anchor.regular (h : Anchor p q o M) (hx : 2 ≤ X) (cover : M^800 ≤ X^B)
    (hk : 2 ≤ k) (large : 2 ≤ (k - 1 : ℕ) * fraction B) :
    ∀ᶠ w in 𝓝 p, ∀ {m : ℕ} {g : Blocks n m k}, g.Adapted w B X o →
      ∀ {J : Type} [Fintype J] {x : J → Space}, Function.Injective x →
        (∀ j, Nondegenerate w q (x j)) → (Fintype.card J : ℝ) ≤ budget n m B := by
  have hn : 0 < n := Nat.zero_lt_of_lt o.isLt
  filter_upwards [Anchor.near h] with w near m g ok J _ x inj reg
  have avg : ∀ᶠ a in 𝓝 (fun i => (q i : ℂ)), ∀ b, Box n a b → ∀ z, system w b z = 0 →
      ∑ s, g.test B X o (sign s z) ≤ 2^n * ((2*(B:ℝ)+5) / 2^m) := by
    filter_upwards [near.1] with a ha b box z hz
    exact ok.average hx large hz fun i =>
      (ha b box z hz i).trans (mul_le_mul_of_nonneg_right cover (sq_nonneg _))
  have upper := (ok.support hx).sum_le hn (bounded w hn) (by positivity) avg
    ((physical_injective w).comp inj) (fun j => simple (reg j).1 (reg j).2.1)
  calc
    _ = ∑ _j : J, (1:ℝ) := by simp
    _ ≤ ∑ j, g.test B X o (physical w (x j)) := by
      refine Finset.sum_le_sum fun j _ => ok.one_le hx hk ?_ (reg j).1
      intro l r ne
      exact (near.2 _ l r ne).trans (mul_le_mul_of_nonneg_right cover
        (le_max_of_le_left (sq_nonneg _)))
    _ ≤ _ := by
      simpa only [budget,Function.comp_apply,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using upper

end
end Max.Hypotheses.PolyMax.Annulus.Survival
