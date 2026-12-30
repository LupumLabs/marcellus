import Max.Hypotheses.PolyMax.Challenge.Record.Exact.Assembly
import Max.Hypotheses.PolyMax.Challenge.Record.Birth

/-! # Exactly one more equilibrium after splitting a site

Keep every old site and split one charge between it and one adjacent
site. The large opposite strengths are chosen first, then the two
sites are separated by an arbitrarily small nonzero signed distance.
The outer bound allows either a nonzero net charge or a nonzero dipole.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology Set
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {e x₀ : Space} {δ τ R : ℝ}

/-- The exceptional new branch approaches the split site. Every other
branch remains in any prescribed open neighborhood of the old roots. -/
theorem exact_split_in (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (mass : (∑ j, q j) ≠ 0 ∨ (∑ j, q j • p j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (i : Fin n) (he : ‖e‖ = 1) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ U : Set Space, IsOpen U → {x | Equilibrium p q x} ⊆ U →
      ∀ R : ℝ, 0 < R → ∀ᶠ s in 𝓝[≠] (0 : ℝ), ExactSplit p q i e δ t s ∧
        ∃ y, Equilibrium (shift p i e s) (split q i t) y ∧ ‖y - p i‖ < R ∧
          ∀ x, Equilibrium (shift p i e s) (split q i t) x → x ≠ y → x ∈ U := by
  letI : Finite {x | Equilibrium p q x} := finite_coe_iff.mpr (old_finite hp hq mass reg i)
  filter_upwards [split_active hq i,old_branches hp hq mass reg i e hδ,
    birth hp i (hq i) he hδ] with t active old born U op sub R hR
  obtain ⟨g,C,lim,hg⟩ := old
  obtain ⟨y,near,hy,uniq⟩ := born
  exact exact_of_branches hp he active lim hg near hy (uniq C) op sub hR

/-- All sufficiently small nonzero separations produce exactly one new
equilibrium. The same labels work at every equilibrium. -/
theorem exact_split (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (mass : (∑ j, q j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (i : Fin n) (he : ‖e‖ = 1) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ExactSplit p q i e δ t s := by
  filter_upwards [exact_split_in hp hq (Or.inl mass) reg i he hδ] with t h
  exact (h univ isOpen_univ (subset_univ _) 1 one_pos).mono fun _ hs => hs.1

/-- An arbitrary pole-free anchor and all old branches share a fixed
open preconnected low-field region as the separation goes to zero.
The one extra equilibrium can be confined to any prescribed radius. -/
theorem exact_split_network (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (mass : (∑ j, q j) ≠ 0 ∨ (∑ j, q j • p j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (i : Fin n) (he : ‖e‖ = 1) (hδ : 0 < δ) (hτ : 0 < τ)
    (off : ∀ j, x₀ ≠ p j) (hR : 0 < R) :
    ∀ᶠ t in atTop, ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧ x₀ ∈ U ∧
      {x | Equilibrium p q x} ⊆ U ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), ExactSplit p q i e δ t s ∧
        U ⊆ smallField (shift p i e s) (split q i t) τ ∧
        ∃ y, Equilibrium (shift p i e s) (split q i t) y ∧ ‖y - p i‖ < R ∧
          ∀ x, Equilibrium (shift p i e s) (split q i t) x → x ≠ y → x ∈ U := by
  letI : Finite {x | Equilibrium p q x} := finite_coe_iff.mpr (old_finite hp hq mass reg i)
  filter_upwards [exact_split_in hp hq mass reg i he hδ,anchored (q := q) i hτ off]
    with t h net
  obtain ⟨U,op,con,mem,sub,stable⟩ := net
  refine ⟨U,op,con,mem,sub,?_⟩
  have low := ((shift_tendsto p i e).prodMk_nhds tendsto_const_nhds).eventually stable
  filter_upwards [h U op sub R hR,low.filter_mono nhdsWithin_le_nhds] with s hs hu
  exact ⟨hs.1,hu,hs.2⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
