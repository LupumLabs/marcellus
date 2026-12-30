import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Chart

/-! # A scale-free adaptive bound and dyadic shell criterion -/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

namespace Adaptive

/-- A numerical constant, independent of the site and charge heights. -/
def constant := 31 * (100^3 + 66548^3)

/-- The centers and the sizes of the gaps may vary from root to root. -/
theorem count (active : ∃ i, q i ≠ 0) (T : Finset Space)
    (good : ∀ x ∈ T, Adaptive p q L x) : T.card ≤ constant * n * (L+1)^3 := by
  classical
  let deep (x : Space) := Deep p q L x
  have a := deep_count (L := L) (p := p) active (T.filter deep)
    fun _ hx => (Finset.mem_filter.mp hx).2
  have b := Conditioned.count (p := p) (L := 25*L+1) active (T.filter fun x => ¬deep x)
    fun x hx => (good x (Finset.mem_filter.mp hx).1).cases.resolve_left (Finset.mem_filter.mp hx).2
  rw [← Finset.card_filter_add_card_filter_not deep]
  refine (Nat.add_le_add a b).trans ?_
  have le : 64*L+100 ≤ 100*(L+1) := by omega
  have le' : 2464*(25*L+1)+64084 ≤ 66548*(L+1) := by omega
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3))
    (Nat.mul_le_mul_left (31*n) (Nat.pow_le_pow_left le' 3))).trans ?_
  exact le_of_eq (by unfold constant; ring)

theorem encard (active : ∃ i, q i ≠ 0) (p : Fin n → Space) (L : ℕ) :
    {x | Adaptive p q L x}.encard ≤ ↑(constant * n * (L+1)^3 : ℕ) := by
  by_contra! lt
  have next : ((constant * n * (L+1)^3 + 1 : ℕ) : ℕ∞) ≤ {x | Adaptive p q L x}.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr lt
  obtain ⟨S,sub,eq⟩ := exists_subset_encard_eq next
  have fin := finite_of_encard_eq_coe eq
  rw [fin.encard_eq_coe_toFinset_card, Nat.cast_inj] at eq
  have le := count (p := p) (L := L) active fin.toFinset fun _ hx =>
    sub (fin.mem_toFinset.mp hx)
  omega

theorem nondegenerate (h : Adaptive p q L x) (active : ∃ i, q i ≠ 0) :
    Nondegenerate p q x := by
  obtain ⟨_,_,cert,_⟩ := h.certificate
  exact cert.nondegenerate active

/-- A sufficient test using a prescribed split parameter, without a maximum. -/
theorem of_split (root : Equilibrium p q x) {j : Fin n} (other : ∃ i, p j ≠ p i)
    {a : ℝ} (ha : 0 ≤ a)
    (split : ∀ i, dist (p j) (p i) ≤ a * dist x (p j) ∨
      dist x (p j) ≤ a * dist (p j) (p i))
    (gain : ∀ v : Space, (a / 2)^L * (slope p q x * ‖v‖) ≤ ‖fderiv ℝ (field p q) x v‖) :
    Adaptive p q L x := by
  have pos := theta_pos_iff.mpr ⟨root.1 j,other⟩
  have le := (theta_le_iff (root.1 j) ha).mpr split
  have hs : 0 ≤ slope p q x := by unfold slope; positivity
  exact ⟨root,j,pos,fun v =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 2)) L) (by positivity)).trans (gain v)⟩

/-- The open annulus between radii 2⁻ʰ r and 2ʰ r about pⱼ contains
no site, where r is the observation radius. At h = 0 this is automatic. -/
def gap (p : Fin n → Space) (x : Space) (j : Fin n) (h : ℕ) : Prop :=
  ∀ i, (2:ℝ)^h * dist (p j) (p i) ≤ dist x (p j) ∨
    (2:ℝ)^h * dist x (p j) ≤ dist (p j) (p i)

/-- A gap of h binary steps on each side permits (h+1)L bits of conditioning. -/
theorem of_dyadic {j : Fin n} {h : ℕ} (other : ∃ i, p j ≠ p i)
    (empty : gap p x j h) (cert : SlopeResolved p q ((h+1)*L) x) :
    Adaptive p q L x := by
  refine of_split cert.root other (by positivity : 0 ≤ ((2:ℝ)^h)⁻¹) ?_ ?_
  · intro i
    rw [le_inv_mul_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity)]
    exact empty i
  · intro v
    rw [show ((2:ℝ)^h)⁻¹/2 = ((2:ℝ)^(h+1))⁻¹ by rw [pow_succ,mul_inv,div_eq_mul_inv],
      inv_pow,← pow_mul,inv_mul_le_iff₀ (by positivity)]
    exact cert.gain v

/-- This test quantifies over labels and gap depths inside the root quantifier. -/
theorem count_dyadic (active : ∃ i, q i ≠ 0) (T : Finset Space)
    (good : ∀ x ∈ T, ∃ j h, (∃ i, p j ≠ p i) ∧ gap p x j h ∧
      SlopeResolved p q ((h+1)*L) x) : T.card ≤ constant * n * (L+1)^3 := by
  refine count (p := p) active T fun x hx => ?_
  obtain ⟨_,_,other,empty,cert⟩ := good x hx
  exact of_dyadic other empty cert

end Adaptive
end
end Max.Hypotheses.PolyMax.Conditioned
