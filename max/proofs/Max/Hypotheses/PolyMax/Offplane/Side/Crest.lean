import Max.Hypotheses.PolyMax.Offplane.Side.Charge
import Max.Hypotheses.PolyMax.Offplane.Side.Support
import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Scale

/-! # A uniqueness criterion for planar crests

Tangent support on the open region of negative definite balanced Hessians forces
the charge map to be injective there. When the unmarked positive charges lie strictly
on one side, the separation theorem puts every light equilibrium in the other open
half-plane, where this criterion applies.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Lone Line
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e x : Space} {b : ℝ} {k l : Fin n}

/-- Lemma A for the charge map. For a unit vector v, distinct sites k, l in the plane
⟪v, ·⟫ = b of all the sites and e nonzero and orthogonal to v and to p l - p k, suppose the
support inequality on the region: for z, z' in the region, the potential of the charges
`charge z` is at the point of z' at most its value at the point of z. Then the charge map is
injective on the region. -/
theorem charge_injOn (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (support : ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z)) :
    Set.InjOn (charge p q k l e) (region p q k l e) := by
  have diff {z : ℝ × ℝ} (hz : z ∈ region p q k l e) :=
    maps_differentiableAt (q := q) kl perp e0 hz.1 hz.2.1
  refine injOn_of_support (region_open kl perp e0) (fun z hz => (diff hz).1.hasFDerivAt)
    (fun z hz => (diff hz).2.2.hasFDerivAt) (fun z hz => (diff hz).2.1.hasFDerivAt)
    ((chart_injOn kl perp e0).mono fun z hz => hz.1)
    (fun z hz w => pot_fderiv hv level kl hve perp e0 hz.1 hz.2.1 w)
    (fun z hz => LinearMap.injective_iff_surjective.mp
      (fderiv_charge_injective hv level kl hve perp e0 hz)) ?_
  intro z hz z' hz'
  have h := support z hz z' hz'
  rw [potential_charges (c := charge p q k l e z) (index_ne kl),
    potential_charges (c := charge p q k l e z) (index_ne kl)] at h
  simp only [pot, chart, dot]
  linarith [h, show (charge p q k l e z).1 * (1 / dist (place p k l e z') (p k)) =
    (charge p q k l e z).1 / dist (place p k l e z') (p k) by ring,
    show (charge p q k l e z).2 * (1 / dist (place p k l e z') (p l)) =
    (charge p q k l e z).2 / dist (place p k l e z') (p l) by ring,
    show (charge p q k l e z).1 * (1 / dist (place p k l e z) (p k)) =
    (charge p q k l e z).1 / dist (place p k l e z) (p k) by ring,
    show (charge p q k l e z).2 * (1 / dist (place p k l e z) (p l)) =
    (charge p q k l e z).2 / dist (place p k l e z) (p l) by ring]

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites and e
nonzero and orthogonal to v and to p l - p k, suppose the support inequality on the region:
for z, z' in the region, the potential of the charges `charge z` is at the point of z' at
most its value at the point of z. Then for every pair c at most one equilibrium of the
charges with -c.1 at site k and -c.2 at site l, with weights of nonpositive sum, in the
plane ⟪v, ·⟫ = b and strictly on the side of e of the line through sites k and l, has
second derivative of the potential negative on every nonzero vector orthogonal to v. -/
theorem crest_subsingleton (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (support : ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z))
    (c : ℝ × ℝ) :
    {x ∈ light p (charges q k l c) | ⟪v, x⟫ = b ∧ 0 < ⟪e, x - p k⟫ ∧
      ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
        iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}.Subsingleton := by
  have lift {x : Space} (hx : x ∈ {x ∈ light p (charges q k l c) | ⟪v, x⟫ = b ∧
      0 < ⟪e, x - p k⟫ ∧ ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
        iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}) :
      ∃ z ∈ region p q k l e, place p k l e z = x ∧ charge p q k l e z = c := by
    obtain ⟨⟨eq, -⟩, on, side, crest⟩ := hx
    obtain ⟨z, rfl⟩ := place_surj hv level kl hve perp e0 on
    have up : z ∈ upperHalf := by
      rw [place_side perp] at side
      exact (pos_iff_pos_of_mul_pos side).mpr (by positivity)
    have away := (mem_iff.mp eq).1
    exact ⟨z, (crest_iff_region hv level kl hve perp e0 up eq).mp crest, rfl,
      (equilibrium_iff hv level kl hve perp e0 up away c).mp eq⟩
  intro x hx y hy
  obtain ⟨z, hz, rfl, hc⟩ := lift hx
  obtain ⟨z', hz', rfl, hc'⟩ := lift hy
  rw [charge_injOn hv level kl hve perp e0 support hz hz' (hc.trans hc'.symm)]

/-- One-sided configurations, given the support inequality. Let v be a unit vector, the sites
lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct, e be nonzero and orthogonal to v and
to p l - p k, every other site carry a positive charge and lie strictly on the side of -e
of the line through sites k and l, and some other site exist. Suppose the support inequality
on the region: for z, z' in the region, the potential of the charges `charge z` is at the
point of z' at most its value at the point of z. Then for every pair c of nonnegative
numbers at most one equilibrium of the charges with -c.1 at site k and -c.2 at site l has
weights of nonpositive sum and second derivative of the potential negative on every nonzero
vector orthogonal to v. -/
theorem crest_of_support (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l)
    (support : ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z))
    {c : ℝ × ℝ} (c1 : 0 ≤ c.1) (c2 : 0 ≤ c.2) :
    {x ∈ light p (charges q k l c) | ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}.Subsingleton := by
  have hpos : ∀ j, 0 < charges q k l c j → -⟪e, p k⟫ < ⟪-e, p j⟫ := by
    intro j hj
    by_cases jk : j = k
    · rw [jk, charges_left (index_ne kl)] at hj
      linarith
    by_cases jl : j = l
    · rw [jl, charges_right] at hj
      linarith
    have h := below j jk jl
    rw [inner_sub_right] at h
    rw [inner_neg_left]
    linarith
  have hneg : ∀ j, charges q k l c j < 0 → ⟪-e, p j⟫ ≤ -⟪e, p k⟫ := by
    intro j hj
    by_cases jk : j = k
    · rw [jk, inner_neg_left]
    by_cases jl : j = l
    · rw [jl, inner_neg_left]
      rw [inner_sub_right] at perp
      linarith
    rw [charges_other jk jl] at hj
    linarith [pos j jk jl]
  have hsome : ∃ j, 0 < charges q k l c j := by
    obtain ⟨j, jk, jl⟩ := other
    exact ⟨j, by rw [charges_other jk jl]; exact pos j jk jl⟩
  intro x hx y hy
  have into {x : Space} (hx : x ∈ {x ∈ light p (charges q k l c) | ∀ w : Space, ⟪v, w⟫ = 0 →
      w ≠ 0 → iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}) :
      x ∈ {x ∈ light p (charges q k l c) | ⟪v, x⟫ = b ∧ 0 < ⟪e, x - p k⟫ ∧
        ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
          iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0} := by
    obtain ⟨-, above⟩ := Offplane.Twin.Count.apart hpos hneg hsome hx.1
    refine ⟨hx.1, ?_, ?_, hx.2⟩
    · by_contra off
      have mem : x ∈ Offplane.side p (charges q k l c) v b (⟪v, x⟫ - b) :=
        ⟨hx.1.1, mul_self_pos.mpr (sub_ne_zero.mpr off)⟩
      rw [Offplane.Twin.Count.apart_side level hpos hneg hsome] at mem
      exact mem
    · rw [inner_neg_left] at above
      rw [inner_sub_right]
      linarith
  exact crest_subsingleton hv level kl hve perp e0 support c (into hx) (into hy)

end
end Max.Hypotheses.PolyMax.Offplane.Side
