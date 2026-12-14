import Max.Hypotheses.Electrostatics.KelvinSymmetrySeven

/-! # Recovering the inversion sphere and pairs from any infinite subset

Two spheres with distinct centers would fix distance ratios to both
centers and a reflected center. An extra fixed ratio between sites would
combine with a partner ratio. Each would require eight sites.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin.SpherePairs

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {C : ℝ} {k : ι} {τ : ι → ι}
  {S : Set V}

private theorem no_triple (size : Fintype.card ι = 7) (dim : Module.finrank ℝ V = 3)
    (span : affineSpan ℝ (Set.range p) = ⊤) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (many : S.Infinite) (ex : ∀ x ∈ S, Exceptional p q x)
    {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {u v : ℝ}
    (hu : ∀ x ∈ S, dist x b ^ 2 = u * dist x a ^ 2)
    (hv : ∀ x ∈ S, dist x c ^ 2 = v * dist x a ^ 2) : False := by
  obtain ⟨T, sub, shape⟩ := triple_locus dim ab ac bc many hu hv
  have hits : {x | x ∈ T ∧ Exceptional p q x}.Infinite :=
    many.mono fun x hx => ⟨sub hx, ex x hx⟩
  have cost : 8 ≤ Fintype.card ι :=
    shape.elim (fun h => h.eight_le hp hq span hits) (fun h => h.eight_le hp hq span hits)
  omega

theorem sphere_unique (H : SpherePairs p q C k τ)
    (size : Fintype.card ι = 7) (dim : Module.finrank ℝ V = 3)
    (span : affineSpan ℝ (Set.range p) = ⊤) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (many : S.Infinite) (ex : ∀ x ∈ S, Exceptional p q x)
    {o : V} {r : ℝ} (sphere : ∀ x ∈ S, dist x o = r) :
    o = p k ∧ r = q k / C := by
  let R := q k / C
  have chk (x) (hx : x ∈ S) : dist x (p k) = R := H.on_sphere size dim span hp hq (ex x hx)
  obtain ⟨x, hx⟩ := many.nonempty
  by_cases e : p k = o
  · exact ⟨e.symm, (sphere x hx).symm.trans (e ▸ chk x hx)⟩
  have nz : R ≠ 0 := H.positive.ne'
  let c := o + o - p k
  have ac : p k ≠ c := by
    intro h
    apply e
    have z : (2 : ℝ) • (p k - o) = 0 := by
      unfold c at h
      linear_combination (norm := module) h
    exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left two_ne_zero)
  have bc : o ≠ c := by
    intro h
    apply e
    unfold c at h
    linear_combination (norm := module) h
  exfalso
  apply no_triple size dim span hp hq many ex e ac bc
    (u := r ^ 2 / R ^ 2) (v := (2 * r ^ 2 + 2 * dist o (p k) ^ 2 - R ^ 2) / R ^ 2)
  · intro y hy
    rw [chk _ hy, sphere _ hy, div_mul_cancel₀ _ (pow_ne_zero 2 nz)]
  intro y hy
  rw [chk _ hy, div_mul_cancel₀ _ (pow_ne_zero 2 nz), ← chk y hy, ← sphere y hy]
  simp only [dist_eq_norm]
  rw [show y - c = (y - o) - (o - p k) by unfold c; module,
    ← sub_add_sub_cancel y o (p k), norm_sub_sq_real, norm_add_sq_real]
  ring

private theorem partner (H : SpherePairs p q C k τ)
    (size : Fintype.card ι = 7) (dim : Module.finrank ℝ V = 3)
    (span : affineSpan ℝ (Set.range p) = ⊤) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (many : S.Infinite) (ex : ∀ x ∈ S, Exceptional p q x)
    {i j : ι} (ij : i ≠ j) (ik : i ≠ k) {u : ℝ}
    (h : ∀ x ∈ S, dist x (p j) = u * dist x (p i)) : j = τ i := by
  by_contra e
  apply no_triple size dim span hp hq many ex (hp.ne ij) (hp.ne (H.moved ik).symm)
    (hp.ne e) (u := u ^ 2) (v := (-q (τ i) / q i) ^ 2)
  · intro x hx
    rw [h _ hx, mul_pow]
  intro x hx
  have rad := H.on_sphere size dim span hp hq (ex x hx)
  have law := ((H.geometry size dim span hp hq i ik).2.2 x).mpr rad
  rw [← mul_pow]
  congr 1
  field_simp [hq]
  linear_combination law

/-- Exactly the three finite pairs give constant ratios on infinite subsets. -/
theorem ratio_iff (H : SpherePairs p q C k τ)
    (size : Fintype.card ι = 7) (dim : Module.finrank ℝ V = 3)
    (span : affineSpan ℝ (Set.range p) = ⊤) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (many : S.Infinite) (ex : ∀ x ∈ S, Exceptional p q x)
    {i j : ι} (ij : i ≠ j) {u : ℝ} :
    (∀ x ∈ S, dist x (p j) = u * dist x (p i)) ↔ j = τ i ∧ u = -q j / q i := by
  have formula (h : j = τ i) (x) (hx : x ∈ S) :
      dist x (p j) = -q j / q i * dist x (p i) := by
    have ik : i ≠ k := by
      rintro rfl
      exact ij (h.trans H.fixed).symm
    subst j
    have rad := H.on_sphere size dim span hp hq (ex x hx)
    have law := ((H.geometry size dim span hp hq i ik).2.2 x).mpr rad
    field_simp [hq]
    linear_combination law
  constructor
  · intro h
    obtain ⟨x, hx⟩ := many.nonempty
    have pair : j = τ i := by
      by_cases ik : i = k
      · have jk : j ≠ k := ik ▸ ij.symm
        have nu : u ≠ 0 := fun hu => dist_ne_zero.mpr ((ex x hx).1.1 j)
          (by rw [h _ hx, hu, zero_mul])
        have e := H.partner size dim span hp hq many ex ij.symm jk
          (u := u⁻¹) (fun y hy => by rw [h y hy, inv_mul_cancel_left₀ nu])
        rw [e, H.inv j]
      exact H.partner size dim span hp hq many ex ij ik h
    exact ⟨pair, mul_right_cancel₀ (dist_ne_zero.mpr ((ex x hx).1.1 i))
      ((h x hx).symm.trans (formula pair x hx))⟩
  rintro ⟨pair, rfl⟩
  exact formula pair

/-- The potential, center index and permutation are uniquely determined. -/
theorem unique (H : SpherePairs p q C k τ)
    (size : Fintype.card ι = 7) (dim : Module.finrank ℝ V = 3)
    (span : affineSpan ℝ (Set.range p) = ⊤) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : {x | Exceptional p q x}.Infinite) {L : ℝ} {l : ι} {σ : ι → ι}
    (G : SpherePairs p q L l σ) : L = C ∧ l = k ∧ σ = τ := by
  obtain ⟨x, hx⟩ := inf.nonempty
  have level := (G.level size dim span hp hq hx).symm.trans (H.level size dim span hp hq hx)
  have center := H.sphere_unique size dim span hp hq inf (fun _ h => h)
    (fun _ h => G.on_sphere size dim span hp hq h)
  have e := hp center.1
  subst L l
  refine ⟨rfl, rfl, ?_⟩
  funext i
  by_cases hi : i = k
  · rw [hi, G.fixed, H.fixed]
  exact hp ((G.geometry size dim span hp hq i hi).1.trans
    (H.geometry size dim span hp hq i hi).1.symm)

end Max.Hypotheses.Electrostatics.Kelvin.SpherePairs
