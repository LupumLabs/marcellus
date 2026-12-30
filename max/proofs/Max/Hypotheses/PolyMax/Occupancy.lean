import Max.Hypotheses.PolyMax.Regular
import Max.Hypotheses.PolyMax.Mask
import Max.Hypotheses.Electrostatics.JetPersistence
import Max.Hypotheses.PolyMax.Conditioned.Network.Paths

/-! # How hard is counting inside one component?

Four new positive charges suffice to move any finite set of regular
equilibria into one component at any prescribed positive threshold.
No old charge or site needs to change.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology Set
set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι → Space} {q : ι → ℝ}
  {x : κ → Space} {τ : ℝ}

namespace Tetrahedron

private def family (p : ι → Space) (q : ι → ℝ) (s t : ℝ) (y : Space) :=
  field p q y + s⁻¹ • extra t y

private theorem branch (s : ℝ) {y : Space} (h : Nondegenerate p q y) :
    ∃ g : ℝ → Space, g 0 = y ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝 0, family p q s t (g t) = 0 ∧
        Function.Bijective (fderiv ℝ (family p q s t) (g t)) := by
  have zero : family p q s 0 = field p q := by funext z; simp [family, extra_zero]
  refine JetPersistence.persistence_at ?_ (by rw [zero]; exact h.1.2) (by rw [zero]; exact h.2)
  have hf := (contDiffAt_uncurry_field (q := q) h.1.1).comp ((0 : ℝ),y)
    (f := fun z : ℝ × Space => (q,z.2)) (contDiffAt_const.prodMk contDiffAt_snd)
  exact hf.add ((smooth_extra y).const_smul s⁻¹)

private theorem regular {s t : ℝ} (ht : 0 < t) {U : Set Space} (hu : IsOpen U)
    (sub : U ⊆ smallField (extend p t) (charges q s t) τ) {y : Space} (hy : y ∈ U)
    (zero : family p q s t y = 0)
    (inv : Function.Bijective (fderiv ℝ (family p q s t) y)) :
    Nondegenerate (extend p t) (charges q s t) y := by
  have eq : field (extend p t) (charges q s t) =ᶠ[𝓝 y] family p q s t := by
    filter_upwards [hu.mem_nhds hy] with z hz
    apply field_extend ht
    intro i
    apply dist_pos.mpr
    intro h
    apply (sub hz).1 (.inr i)
    change z = t⁻¹ • vertex i
    rw [← h, inv_smul_smul₀ ht.ne']
  exact ⟨⟨(sub hy).1, eq.eq_of_nhds.trans zero⟩, by rw [eq.fderiv_eq]; exact inv⟩

/-- An arbitrarily distant tetrahedron puts all the selected regular roots
in one low-field component. The roots converge to their old locations. -/
theorem one_component (inj : Function.Injective p) (hx : Function.Injective x)
    (roots : ∀ k, Nondegenerate p q (x k)) (hτ : 0 < τ) :
    ∃ s : ℝ, 0 < s ∧ ∃ g : ℝ → κ → Space, g 0 = x ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (extend p t) ∧ Function.Injective (g t) ∧
        (∀ k, Nondegenerate (extend p t) (charges q s t) (g t k)) ∧
        ∃ U : Set Space, IsPreconnected U ∧ range (g t) ⊆ U ∧
          U ⊆ smallField (extend p t) (charges q s t) τ := by
  obtain ⟨K,compact,con,mem,away⟩ := compact_network fun k => (roots k).1.1
  obtain ⟨s,hs,U,hu,sub,cover⟩ := cover_compact q hτ compact away
  choose f hf hc reg using fun k => branch s (roots k)
  let g := fun t k => f k t
  refine ⟨s,hs,g,funext hf,continuousAt_pi.mpr hc,?_⟩
  have sep : ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (g t) := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → g t i ≠ g t j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases e : i = j
      · exact Eventually.of_forall fun _ ne => (ne e).elim
      exact (((hc i).ne_iff_eventually_ne (hc j)).mp (by rw [hf,hf]; exact hx.ne e)).mono
        fun _ h _ => h
    exact h.mono fun _ h i j eq => by_contra fun ne => h i j ne eq
  obtain ⟨A,ha,ca,subA,inU⟩ :
      ∃ A : Set Space, IsOpen A ∧ IsPreconnected A ∧ K ⊆ A ∧ A ⊆ U := by
    rcases K.eq_empty_or_nonempty with e | ⟨a,ha⟩
    · exact ⟨∅,isOpen_empty,isPreconnected_empty,e ▸ Subset.rfl,empty_subset _⟩
    exact ⟨connectedComponentIn U a,hu.connectedComponentIn,isPreconnected_connectedComponentIn,
      con.subset_connectedComponentIn ha sub,connectedComponentIn_subset ..⟩
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, g t k ∈ A :=
    eventually_all.mpr fun k => (hc k).eventually (ha.eventually_mem
      (by rw [hf]; exact subA (mem (mem_range_self k))))
  filter_upwards [extend_injective inj, cover, sep.filter_mono nhdsWithin_le_nhds,
    near.filter_mono nhdsWithin_le_nhds, (eventually_all.mpr reg).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hi ht hg hn hr hp
  exact ⟨hi,hg,fun k => regular hp hu ht (inU (hn k)) (hr k).1 (hr k).2,
    A,ca,range_subset_iff.mpr hn,inU.trans ht⟩

end Tetrahedron

/-- All selected regular roots must lie in a single connected part of
the small-field region. The threshold can depend on the site count. -/
def OccupancyBound (threshold : ℕ → ℝ) (B : ℕ → ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (p : I → Space) (q : I → ℝ) (x : J → Space),
    Function.Injective p → (∀ i, q i ≠ 0) → Function.Injective x →
    (∀ j, Nondegenerate p q (x j)) →
    (∃ U : Set Space, IsPreconnected U ∧ range x ⊆ U ∧
      U ⊆ smallField p q (threshold (Fintype.card I))) →
    Fintype.card J ≤ B (Fintype.card I)

/-- An arbitrary one-component estimate gives the same global estimate
at four additional sites. No monotonicity assumption on B is required. -/
theorem OccupancyBound.regular {threshold : ℕ → ℝ} {B : ℕ → ℕ}
    (count : OccupancyBound threshold B) (pos : ∀ n, 0 < threshold n) :
    RegularBound (fun n => B (n+4)) := by
  intro I J _ _ _ p q x hp hq hx reg
  obtain ⟨s,hs,g,_,_,near⟩ := Tetrahedron.one_component hp hx reg
    (pos (Fintype.card (I ⊕ Fin 4)))
  obtain ⟨t,ht,inj,hg,hreg,one⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and near).exists
  have nz : ∀ i, Tetrahedron.charges q s t i ≠ 0 := by
    rintro (i | i)
    · exact hq i
    · have := Tetrahedron.pos
      simp only [Tetrahedron.charges, Sum.elim_inr, Tetrahedron.strengths]
      positivity
  have bound := count _ _ _ inj nz hg hreg one
  rw [Fintype.card_sum, Fintype.card_fin] at bound
  exact bound

def PolynomialOccupancy (threshold : ℕ → ℝ) : Prop :=
  ∃ C d : ℕ, OccupancyBound threshold (fun n => C * n ^ d)

/-- Even a superexponentially small threshold cannot lower the exponent
needed for regular equilibria. -/
theorem regular_power_iff_occupancy {threshold : ℕ → ℝ} (pos : ∀ n, 0 < threshold n) (d : ℕ) :
    (∃ C : ℕ, RegularBound (fun n => C * n ^ d)) ↔
      ∃ C : ℕ, OccupancyBound threshold (fun n => C * n ^ d) := by
  constructor
  · rintro ⟨C,count⟩
    exact ⟨C,fun p q x hp hq hx reg _ => count p q x hp hq hx reg⟩
  rintro ⟨C,count⟩
  refine ⟨C * 5^d,?_⟩
  intro I J _ _ _ p q x hp hq hx reg
  have bound := count.regular pos p q x hp hq hx reg
  dsimp only at bound ⊢
  rw [mul_assoc, ← mul_pow]
  exact bound.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (by have := Fintype.card_pos (α := I); omega) d))

theorem regular_iff_occupancy {threshold : ℕ → ℝ} (pos : ∀ n, 0 < threshold n) :
    RegularPolynomialMaxwell ↔ PolynomialOccupancy threshold := by
  unfold RegularPolynomialMaxwell PolynomialOccupancy
  rw [exists_comm, exists_comm (p := fun C d : ℕ =>
    OccupancyBound threshold (fun n => C * n ^ d))]
  exact exists_congr (regular_power_iff_occupancy pos)

end
end Max.Hypotheses.PolyMax
