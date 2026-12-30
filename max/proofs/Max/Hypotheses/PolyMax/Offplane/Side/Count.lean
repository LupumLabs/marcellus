import Max.Hypotheses.PolyMax.Offplane.Side.Certificate
import Max.Hypotheses.PolyMax.Offplane.Side.Cloud
import Max.Hypotheses.PolyMax.Offplane.Side.Crest

/-! # Two negative charges with every positive charge on one side: at most one crest

Sites of space lie in the plane where the inner product with the unit vector v is b. Sites k
and l are distinct and carry the charges -c.1 and -c.2 with c.1, c.2 ≥ 0. Every other site
carries a positive charge and lies strictly on the side of -e of the line through sites k and
l, for a nonzero vector e orthogonal to v and to p l - p k. Call a crest an equilibrium whose
weights have nonpositive sum and at which the second derivative of the potential is negative
on the nonzero vectors orthogonal to v.

* `Side.one_sided`: if some site other than k and l exists, there is at most one crest.
* `Side.crest_any`: the same for charges q with q k ≤ 0 and q l ≤ 0, in the form of
  `Offplane.three_crest_any`.
* `Side.crest_encard`: the same as a bound of the cardinality by 1.
* `Side.support`: for z, z' in the region, assign the negatives of the two components of
  `charge z` to the marked sites. The resulting potential at the point of z' is at most
  its value at the point of z. This needs no site other than k and l.
* `Side.certificate`: for z, z' in the upper half-plane, with or without the region, the
  defect from z to z' is at least half the edge weights `Side.link` of the configuration at
  the point of z paired with the base kernel, plus half those at the point of z' paired with
  the tip kernel, both kernels taken at the ratios of the two points.

Proofs. The positive charges are swept onto the wall, the plane through sites k and l that
contains v: against the density `Side.cloud` ≥ 0 on the wall, the defects and the second
derivatives of unit charges at the points of the wall integrate to those of the
configuration (`Side.swept_defect`, `Side.swept_curve`). `certificate` is the integral of the
certificate of one point of the wall (`Side.wall_certificate`). For z in the region the edge
weights of the configuration have a nonnegative graph form (`Side.link_form_nonneg`): by
`Side.wall_curve` that form at three reals d is -2/3 times the second derivative of the
balanced potential at the point of z along a vector orthogonal to v, chosen by
`Side.tilt_surj`, and that second derivative is not positive by `Offplane.crest_iff`. Both
kernels pair nonnegatively with such weights (`Side.baseKernel_pairing`,
`Side.tipKernel_pairing`), which gives `support`. `one_sided` is `Side.crest_of_support` with
`support`.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Lone Line MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

/-- The edge weight of atoms i and j of the configuration at a point x: the integral over the
wall of the density of the sweep times the edge weight of the point of the wall. -/
def link (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e v x : Space) (i j : Fin 3) : ℝ :=
  ∫ σ, cloud p q k l e v σ * edge p k l v x σ i j

/-- For a family g of functions on the wall indexed by two atoms, each integrable, and reals
a i j, the sum of g i j times a i j is integrable and its integral is the sum of the
integrals of g i j times a i j. -/
private theorem integral_form {g : ℝ × ℝ → Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, Integrable (fun σ => g σ i j)) (a : Fin 3 → Fin 3 → ℝ) :
    Integrable (fun σ => ∑ i, ∑ j, g σ i j * a i j) ∧
      ∫ σ, ∑ i, ∑ j, g σ i j * a i j = ∑ i, ∑ j, (∫ σ, g σ i j) * a i j := by
  have each (i j : Fin 3) : Integrable (fun σ => g σ i j * a i j) := (hg i j).mul_const _
  have row (i : Fin 3) : Integrable (fun σ => ∑ j, g σ i j * a i j) :=
    integrable_finsetSum _ fun j _ => each i j
  refine ⟨integrable_finsetSum _ fun i _ => row i, ?_⟩
  rw [integral_finsetSum _ fun i _ => row i]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => each i j]
  exact sum_congr rfl fun j _ => integral_mul_const _ _

/-- The certificate. Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k
and l be distinct, e be nonzero and orthogonal to v and to p l - p k, and every other site
carry a positive charge and lie strictly on the side of -e of the line through sites k and
l. For z, z' in the upper half-plane, half the sum of the edge weights of the configuration
at the point of z times the base kernel at the ratios of the two points, plus half the sum
of those at the point of z' times the tip kernel at the ratios, is at most the positive
potential at z, plus the product of the charge map at z with the difference of the chart at
z' and z, minus the positive potential at z'. -/
theorem certificate (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    {z z' : ℝ × ℝ} (hz : z ∈ upperHalf) (hz' : z' ∈ upperHalf) :
    1 / 2 * ∑ i, ∑ j, link p q k l e v (place p k l e z) i j *
          baseKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) +
        1 / 2 * ∑ i, ∑ j, link p q k l e v (place p k l e z') i j *
          tipKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) ≤
      pot p q k l e z + dot (charge p q k l e z) (chart p k l e z' - chart p k l e z) -
        pot p q k l e z' := by
  obtain ⟨dI, dE⟩ := swept_defect (q := q) hv level kl hve perp e0 below hz hz'
  obtain ⟨aI, aE⟩ := integral_form
    (fun i j => swept_edge (q := q) hv level kl hve perp e0 below hz i j)
    (fun i j => baseKernel (ratio p k l (place p k l e z) (place p k l e z') i)
      (ratio p k l (place p k l e z) (place p k l e z') j))
  obtain ⟨bI, bE⟩ := integral_form
    (fun i j => swept_edge (q := q) hv level kl hve perp e0 below hz' i j)
    (fun i j => tipKernel (ratio p k l (place p k l e z) (place p k l e z') i)
      (ratio p k l (place p k l e z) (place p k l e z') j))
  have left : 1 / 2 * ∑ i, ∑ j, link p q k l e v (place p k l e z) i j *
          baseKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) +
        1 / 2 * ∑ i, ∑ j, link p q k l e v (place p k l e z') i j *
          tipKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) =
      ∫ σ, (1 / 2 * ∑ i, ∑ j, cloud p q k l e v σ * edge p k l v (place p k l e z) σ i j *
          baseKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) +
        1 / 2 * ∑ i, ∑ j, cloud p q k l e v σ * edge p k l v (place p k l e z') σ i j *
          tipKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j)) := by
    rw [integral_add (aI.const_mul _) (bI.const_mul _), integral_const_mul,
      integral_const_mul, aE, bE]
    rfl
  rw [left, ← dE]
  refine integral_mono ((aI.const_mul _).add (bI.const_mul _)) dI fun σ => ?_
  have h := mul_le_mul_of_nonneg_left (wall_certificate hv level kl hve perp e0 hz hz' σ)
    (cloud_nonneg (v := v) pos below σ)
  refine le_of_eq_of_le ?_ h
  simp only [Fin.sum_univ_three]
  ring

/-- Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct,
e be nonzero and orthogonal to v and to p l - p k, and every other site lie strictly on the
side of -e of the line through sites k and l. For z in the region the edge weights of the
configuration at the point of z have a nonnegative graph form: for any three reals d the sum
of the edge weights times (d i - d j)² is nonnegative. -/
theorem link_form_nonneg (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) {z : ℝ × ℝ}
    (hz : z ∈ region p q k l e) (d : Fin 3 → ℝ) :
    0 ≤ ∑ i, ∑ j, link p q k l e v (place p k l e z) i j * (d i - d j) ^ 2 := by
  obtain ⟨up, away, m, f⟩ := hz
  obtain ⟨ξ, hξ, ht⟩ := tilt_surj level kl hve perp e0 up d
  obtain ⟨-, cE⟩ := swept_curve (q := q) hv level kl hve perp e0 below up ξ
  obtain ⟨-, gE⟩ := integral_form
    (fun i j => swept_edge (q := q) hv level kl hve perp e0 below up i j)
    (fun i j => (d i - d j) ^ 2)
  have neg : iteratedFDeriv ℝ 2 (potential (charges q k l (charge p q k l e z)) p)
      (place p k l e z) ![ξ, ξ] ≤ 0 := by
    by_cases ξ0 : ξ = 0
    · rw [iteratedFDeriv_two_apply, ξ0]
      simp
    · exact ((crest_iff hv level (place_level level hve z) away).mpr ⟨m, f⟩ ξ hξ ξ0).le
  have eq : ∫ σ, cloud p q k l e v σ * curve p k l (wall p k l v σ) (place p k l e z) ξ =
      -(3 / 2) * ∑ i, ∑ j, link p q k l e v (place p k l e z) i j * (d i - d j) ^ 2 := by
    have fold : ∑ i, ∑ j, link p q k l e v (place p k l e z) i j * (d i - d j) ^ 2 =
        ∫ σ, ∑ i, ∑ j, cloud p q k l e v σ * edge p k l v (place p k l e z) σ i j *
          (d i - d j) ^ 2 := gE.symm
    rw [fold, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only
    rw [wall_curve hv level kl hve perp e0 up σ hξ]
    simp only [ht, Fin.sum_univ_three]
    ring
  rw [cE] at eq
  linarith

/-- The support inequality. Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b,
sites k and l be distinct, e be nonzero and orthogonal to v and to p l - p k, and every other
site carry a positive charge and lie strictly on the side of -e of the line through sites k
and l. For z, z' in the region, assign the negatives of the components of `charge z` to
the marked sites. The resulting potential at the point of z' is at most its value at the
point of z. -/
theorem support (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) :
    ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z) := by
  intro z hz z' hz'
  have ρ0 (i : Fin 3) := ratio_pos (p := p) (k := k) (l := l) perp e0 hz.1 hz'.1 i
  have cert := certificate (q := q) hv level kl hve perp e0 pos below hz.1 hz'.1
  have base := baseKernel_pairing _ ρ0 _
    (link_form_nonneg (q := q) hv level kl hve perp e0 below hz)
  have tip := tipKernel_pairing _ ρ0 _
    (link_form_nonneg (q := q) hv level kl hve perp e0 below hz')
  rw [potential_charges (c := charge p q k l e z) (index_ne kl),
    potential_charges (c := charge p q k l e z) (index_ne kl)]
  simp only [pot, chart, dot, Prod.fst_sub, Prod.snd_sub, mul_sub, mul_one_div] at cert
  linarith

/-- One-sided configurations. Let v be a unit vector, the sites lie in the plane
⟪v, ·⟫ = b, sites k and l be distinct, e be nonzero and orthogonal to v and to p l - p k,
every other site carry a positive charge and lie strictly on the side of -e of the line
through sites k and l, and some other site exist. Then for every pair c of nonnegative
numbers at most one equilibrium of the charges with -c.1 at site k and -c.2 at site l has
weights of nonpositive sum and second derivative of the potential negative on every nonzero
vector orthogonal to v. -/
theorem one_sided (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l) {c : ℝ × ℝ} (c1 : 0 ≤ c.1) (c2 : 0 ≤ c.2) :
    {x ∈ light p (charges q k l c) | ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}.Subsingleton :=
  crest_of_support hv level kl hve perp e0 pos below other
    (support hv level kl hve perp e0 pos below) c1 c2

/-- Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct
and carry charges q k ≤ 0 and q l ≤ 0, e be nonzero and orthogonal to v and to p l - p k,
every other site carry a positive charge and lie strictly on the side of -e of the line
through sites k and l, and some other site exist. Then at most one equilibrium has weights of
nonpositive sum and second derivative of the potential negative on the nonzero vectors
orthogonal to v. -/
theorem crest_any (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (hk : q k ≤ 0) (hl : q l ≤ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l) :
    {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton := by
  have same : charges q k l (-q k, -q l) = q := by
    simp [charges]
  have h := one_sided (q := q) hv level kl hve perp e0 pos below other (c := (-q k, -q l))
    (neg_nonneg.mpr hk) (neg_nonneg.mpr hl)
  rwa [same] at h

/-- Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct
and carry charges q k ≤ 0 and q l ≤ 0, e be nonzero and orthogonal to v and to p l - p k,
every other site carry a positive charge and lie strictly on the side of -e of the line
through sites k and l, and some other site exist. Then the equilibria with weights of
nonpositive sum and second derivative of the potential negative on the nonzero vectors
orthogonal to v number at most one. -/
theorem crest_encard (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (hk : q k ≤ 0) (hl : q l ≤ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l) :
    {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.encard ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.mpr
    (crest_any hv level kl hve perp e0 hk hl pos below other)

end
end Max.Hypotheses.PolyMax.Offplane.Side
