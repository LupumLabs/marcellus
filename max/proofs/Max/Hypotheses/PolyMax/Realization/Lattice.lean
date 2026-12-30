import Max.Hypotheses.PolyMax.Discrete.Dilation
import Max.Hypotheses.PolyMax.Witness.Basic
import Max.Hypotheses.PolyMax.Witness.Complete
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Exact integer certificates from rational Coulomb data

Clear the site and strength denominators separately. A change of units
transports the entire equilibrium set. A finite list of regular roots
gives a certificate of its cardinality without perturbing the inputs.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics

set_option autoImplicit false

section Dilation

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {a b : ℝ}

/-- Scaling the sites by a and the strengths by b sends every equilibrium
to its dilation by a, with no additional equilibria. -/
theorem dilate_equilibria (ha : 0 < a) (hb : b ≠ 0) :
    {y | Equilibrium (a • p) (b • q) y} = (a • ·) '' {x | Equilibrium p q x} := by
  have eq (x : Space) : Equilibrium (a • p) (b • q) (a • x) ↔ Equilibrium p q x := by
    simp only [Equilibrium, Pi.smul_apply, (smul_right_injective Space ha.ne').ne_iff,
      field_dilate p q x ha, smul_eq_zero, or_iff_right (div_ne_zero hb (pow_ne_zero 2 ha.ne'))]
  ext y
  constructor
  · intro hy
    exact ⟨a⁻¹ • y, (eq _).mp (by rwa [smul_inv_smul₀ ha.ne']), smul_inv_smul₀ ha.ne' _⟩
  · rintro ⟨x, hx, rfl⟩
    exact (eq x).mpr hx

theorem dilate_regular (ha : 0 < a) (hb : b ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∀ y, Equilibrium (a • p) (b • q) y → Nondegenerate (a • p) (b • q) y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (dilate_equilibria (p := p) (q := q) ha hb).le hy
  exact regular_dilate (reg x hx) ha hb

theorem dilate_finite (ha : 0 < a) (hb : b ≠ 0) (fin : {x | Equilibrium p q x}.Finite) :
    {y | Equilibrium (a • p) (b • q) y}.Finite := by
  rw [dilate_equilibria ha hb]
  exact fin.image _

theorem dilate_count (ha : 0 < a) (hb : b ≠ 0) :
    {y | Equilibrium (a • p) (b • q) y}.ncard = {x | Equilibrium p q x}.ncard := by
  rw [dilate_equilibria ha hb, Set.ncard_image_of_injective _ (smul_right_injective Space ha.ne')]

theorem dilate_mass (hb : b ≠ 0) (mass : ∑ i, q i ≠ 0) :
    ∑ i, (b • q) i ≠ 0 := by
  simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using mul_ne_zero hb mass

omit [Fintype ι] in
theorem dilate_sign (hb : 0 < b) (nz : ∀ i, q i ≠ 0) (i : ι) :
    0 < (b • q) i * q i := by
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← sq]
  exact mul_pos hb (sq_pos_of_ne_zero (nz i))

end Dilation

/-- Clear a finite family with one positive multiplier. -/
theorem clear_denominators {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ (a : ℕ) (z : ι → ℤ), 0 < a ∧ ∀ i, (z i : ℝ) = (a : ℝ) * f i := by
  let a := Finset.univ.lcm fun i => (f i).den
  have pos : 0 < a :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (f i).den_ne_zero)
  have divis (i) : (f i).den ∣ a := Finset.dvd_lcm (Finset.mem_univ i)
  choose k hk using divis
  refine ⟨a, fun i => (f i).num * (k i : ℤ), pos, fun i => ?_⟩
  rw [hk i, Rat.cast_def]
  push_cast
  have hn : ((f i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (f i).den_ne_zero
  field_simp

/-- Clear only the length denominators, keeping a prescribed integer
charge encoding. Taking the charge scale to be one preserves unit signs. -/
theorem lattice_certificate_at {N m b : ℕ} [NeZero N] {p : Fin N → Space} {q : Fin N → ℝ}
    {x : Fin m → Space} (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (rp : ∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = p i j)
    {c : Fin N → ℤ} (hb : 0 < b) (charges : (fun i => (c i : ℝ)) = (b : ℝ) • q)
    (hx : Function.Injective x) (reg : ∀ j, Nondegenerate p q (x j)) :
    ∃ (C : Certificate N m) (a : ℕ), C.Valid ∧ 0 < a ∧
      latticeSite ∘ C.sites = (a : ℝ) • p ∧ C.charges = c := by
  obtain ⟨v, hv⟩ := rp
  obtain ⟨a, z, ha, hz⟩ := clear_denominators (Function.uncurry v)
  have pos : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  let u := Function.curry z
  have sites : latticeSite ∘ u = (a : ℝ) • p := by
    ext i j
    change (z (i,j) : ℝ) = (a : ℝ) * p i j
    rw [hz, Function.uncurry_apply_pair, hv]
  have inj : Function.Injective u := by
    apply Function.Injective.of_comp (f := latticeSite)
    rw [sites]
    exact (smul_right_injective Space pos.ne').comp hp
  have nz (i) : c i ≠ 0 := by
    have eq : (c i : ℝ) = (b : ℝ) * q i := congrFun charges i
    exact fun e => mul_ne_zero ne (hq i) (by rw [← eq, e, Int.cast_zero])
  have roots (j) : Nondegenerate (latticeSite ∘ u) (fun i => (c i : ℝ)) ((a : ℝ) • x j) := by
    rw [sites, charges]
    exact regular_dilate (reg j) pos ne
  obtain ⟨boxes, pass, sep⟩ := Witness.complete (p := u) (q := c)
    ((smul_right_injective Space pos.ne').comp hx) roots
  exact ⟨⟨u, c, boxes⟩, a, ⟨Nat.pos_of_ne_zero (NeZero.ne N), inj, nz, pass, sep⟩,
    ha, sites, rfl⟩

/-- A certificate at the exact rational input after common positive
integer dilations of length and charge. The root coordinates can be real. -/
theorem lattice_certificate {N m : ℕ} [NeZero N] {p : Fin N → Space} {q : Fin N → ℝ}
    {x : Fin m → Space} (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (rp : ∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = p i j)
    (rq : ∃ w : Fin N → ℚ, (fun i => (w i : ℝ)) = q)
    (hx : Function.Injective x) (reg : ∀ j, Nondegenerate p q (x j)) :
    ∃ (C : Certificate N m) (a b : ℕ), C.Valid ∧ 0 < a ∧ 0 < b ∧
      latticeSite ∘ C.sites = (a : ℝ) • p ∧ (fun i => (C.charges i : ℝ)) = (b : ℝ) • q := by
  obtain ⟨w, hw⟩ := rq
  obtain ⟨b, c, hb, hc⟩ := clear_denominators w
  have charges : (fun i => (c i : ℝ)) = (b : ℝ) • q := by
    rw [← hw]
    exact funext hc
  obtain ⟨C, a, valid, ha, sites, eq⟩ := lattice_certificate_at hp hq rp hb charges hx reg
  exact ⟨C, a, b, valid, ha, hb, sites, by rw [eq, charges]⟩

end Max.Hypotheses.PolyMax.Realization
