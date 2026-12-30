import Max.Hypotheses.PolyMax.Energy.Area
import Max.Hypotheses.PolyMax.Energy.Balance
import Max.Hypotheses.PolyMax.Energy.Bounds
import Max.Hypotheses.PolyMax.Index.Reduction

/-! # Polynomial Maxwell via signed fibers and signed volume

The tilt may depend on the configuration. A one-sided signed bound on
one nonzero regular level suffices, even if its unsigned count is larger.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics MeasureTheory Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- The level can be taken arbitrarily close to any prescribed vector. -/
theorem frequently_balance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) (v : Space) :
    ∃ᶠ a in 𝓝 v, a ≠ 0 ∧ RegularLevel p q a ∧ (fiber p q a).Finite ∧
      ({x | Equilibrium p q x}.ncard : ℝ) = n + signedFiber p q a := by
  have good := (volume.ae_ne (0 : Space)).and (ae_regular p q)
  refine (mem_closure_iff_frequently.mp (Measure.dense_of_ae good v)).mono ?_
  rintro a ⟨nz, ha⟩
  exact ⟨nz, ha, (balance hp hq far reg nz ha).2⟩

variable {B : ℕ → ℕ}

/-- The only additive cost is the number of sites. -/
theorem FiberBound.isolated (h : FiberBound B) :
    IsolatedBound (fun n => n + B n) := by
  apply Index.isolated_of_full_dipole
  intro n hn p q hp hq dipole s all regular
  have reg (x) (hx : Equilibrium p q x) := regular x ((all x).mpr hx)
  obtain ⟨a, nz, ha, _, le⟩ := h n hn p q hp hq dipole reg
  have eq := (balance hp hq (.inr dipole) reg nz ha).2.2
  have hs : {x | Equilibrium p q x} = (s : Set Space) := Set.ext fun x => (all x).symm
  rw [hs, Set.ncard_coe_finset] at eq
  exact_mod_cast eq.le.trans (add_le_add_right le (n : ℝ))

theorem fiber_of_isolated (h : IsolatedBound B) : FiberBound B := by
  intro n hn p q hp hq dipole reg
  obtain ⟨a, nz, ha, fin, eq⟩ := (frequently_balance hp hq (.inr dipole) reg 0).exists
  refine ⟨a, nz, ha, fin, ?_⟩
  have physical := (balance hp hq (.inr dipole) reg nz ha).1
  have count := h n hn p q hp hq physical.toFinset (by
    intro x hx
    have root := physical.mem_toFinset.mp hx
    exact ⟨root, (reg x root).isolated.mono fun _ e he => e he.2⟩)
  rw [Set.ncard_eq_toFinset_card _ physical] at eq
  have le : (physical.toFinset.card : ℝ) ≤ B n := by exact_mod_cast count
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem lift_power {C d e : ℕ} (le : d ≤ e) (pos : 0 < e)
    (h : FiberBound (fun n => C * n^d)) :
    IsolatedBound (fun n => (1+C) * n^e) := by
  intro n hn p q hp hq s sub
  refine (h.isolated n hn p q hp hq s sub).trans ?_
  change n + C * n^d ≤ (1+C) * n^e
  rw [add_mul, one_mul]
  exact Nat.add_le_add (Nat.le_self_pow pos.ne' _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn le))

theorem isolated_power_iff_fiber {d : ℕ} (hd : 0 < d) :
    (∃ C : ℕ, IsolatedBound (fun n => C * n^d)) ↔
      ∃ C : ℕ, FiberBound (fun n => C * n^d) := by
  constructor
  · rintro ⟨C, h⟩
    exact ⟨C, fiber_of_isolated h⟩
  · rintro ⟨C, h⟩
    exact ⟨_, lift_power le_rfl hd h⟩

theorem polynomial_iff_fiber :
    PolynomialMaxwell ↔ ∃ C d : ℕ, FiberBound (fun n => C * n^d) := by
  constructor
  · rintro ⟨C, d, h⟩
    exact ⟨C, d, fiber_of_isolated h⟩
  · rintro ⟨C, d, h⟩
    exact ⟨_, _, lift_power (le_max_left d 1) (by omega) h⟩

theorem areaBound_iff_fiberBound : AreaBound B ↔ FiberBound B := by
  constructor
  · intro h n hn p q hp hq dip reg
    obtain ⟨a, nz, ha, fin, eq⟩ := (frequently_balance hp hq (.inr dip) reg 0).exists
    refine ⟨a, nz, ha, fin, ?_⟩
    have le := h n hn p q hp hq dip reg
    rwa [area_angles hp hq (.inr dip) reg, eq, add_sub_cancel_left,
      mul_le_mul_iff_right₀ (by positivity : 0 < Real.pi ^ 3)] at le
  · intro h n hn p q hp hq dip reg
    obtain ⟨a, nz, ha, _, le⟩ := h n hn p q hp hq dip reg
    rw [area_angles hp hq (.inr dip) reg, (balance hp hq (.inr dip) reg nz ha).2.2,
      add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left le (by positivity)

theorem isolated_power_iff_area {d : ℕ} (hd : 0 < d) :
    (∃ C : ℕ, IsolatedBound (fun n => C * n^d)) ↔
      ∃ C : ℕ, AreaBound (fun n => C * n^d) := by
  simp_rw [areaBound_iff_fiberBound]
  exact isolated_power_iff_fiber hd

theorem polynomial_iff_area :
    PolynomialMaxwell ↔ ∃ C d : ℕ, AreaBound (fun n => C * n^d) := by
  simp_rw [areaBound_iff_fiberBound]
  exact polynomial_iff_fiber

end
end Max.Hypotheses.PolyMax.Energy
