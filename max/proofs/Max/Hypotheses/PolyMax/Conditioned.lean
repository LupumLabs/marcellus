import Max.Hypotheses.PolyMax.Conditioned.Regions
import Max.Hypotheses.PolyMax.Packing.Charts

/-! # A linear bound for conditioned Maxwell equilibria

A finite family of distance charts handles arbitrary spacings and
signed strengths. The power of the precision parameter is the physical
dimension. The count requires just one active site. Other roots can
be arbitrarily ill-conditioned or nonisolated.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Packing.Charts Set

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space}

def budget (n L : ℕ) := 31 * n * (2464 * L + 64084)^3

theorem count (active : ∃ j, q j ≠ 0) (T : Finset Space)
    (good : ∀ x ∈ T, SlopeResolved p q L x) : T.card ≤ budget n L := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt active.choose.isLt
  have b := count_sites hn p (fun x hx => (good x hx).root.1)
    (fun _ U sub fit => chart_count active U (fun z hz => good z (sub hz)) fit)
  rwa [show degree (2*L+16) = 2464*L+64084 by unfold degree; ring] at b

theorem SlopeResolved.nondegenerate (h : SlopeResolved p q L x) (active : ∃ j, q j ≠ 0) :
    Nondegenerate p q x := by
  let A := (fderiv ℝ (field p q) x).toLinearMap
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have le := h.gain v
    rw [show fderiv ℝ (field p q) x v = 0 from hv,norm_zero,mul_zero] at le
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right le (slope_pos active h.root.1))
  exact ⟨h.root,inj,LinearMap.injective_iff_surjective.mp inj⟩

/-- The whole conditioned set is finite, even for repeated sites. -/
theorem encard (active : ∃ j, q j ≠ 0) (p : Fin n → Space) (L : ℕ) :
    {x | SlopeResolved p q L x}.encard ≤ budget n L := by
  by_contra! lt
  have next : ((budget n L + 1 : ℕ) : ℕ∞) ≤ {x | SlopeResolved p q L x}.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (ENat.add_one_le_iff (by simp)).mpr lt
  obtain ⟨S,sub,eq⟩ := exists_subset_encard_eq next
  have fin := finite_of_encard_eq_coe eq
  rw [fin.encard_eq_coe_toFinset_card, Nat.cast_inj] at eq
  have le := count (p := p) (L := L) active fin.toFinset fun _ hx =>
    sub (fin.mem_toFinset.mp hx)
  omega

def constant : ℕ := 31 * 64084^3

theorem budget_le (n L : ℕ) : budget n L ≤ constant * n * (L+1)^3 := by
  have le : 2464*L+64084 ≤ 64084*(L+1) := by omega
  calc
    budget n L ≤ 31*n * (64084*(L+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = _ := by unfold constant; ring

/-- The amplitude-based hypothesis in R2.H2.R1.H1 implies the slope test. -/
theorem count_resolved (active : ∃ j, q j ≠ 0) (T : Finset Space)
    (good : ∀ x ∈ T, Resolved p q L x) : T.card ≤ constant * n * (L+1)^3 :=
  (count active T (fun x hx => (good x hx).slopeResolved)).trans (budget_le n L)

end
end Max.Hypotheses.PolyMax.Conditioned
