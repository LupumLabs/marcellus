import Navier.CyclicTail.FiveKey

/-! Check the packed sector order against the complete cube-five key list. -/

namespace Navier.CyclicTail.Lattice.Five

set_option autoImplicit false

private def unpack (codes i : ℕ) : ℕ := (codes >>> (10 * i)) % 1024

private def decode (c : ℕ) : Key :=
  (![↑(c / 108), ↑(c / 18 % 6), ↑(c / 3 % 6)], ⟨c % 3, Nat.mod_lt _ (by decide)⟩)

def keyAt (codes i : ℕ) : Key := decode (unpack codes i)

private instance (σ : Sector) (u : Key) : Decidable (valid σ u) := by
  unfold valid inCore
  infer_instance

def indexing (σ : Sector) (codes n : ℕ) : Bool :=
  (List.range n).map (unpack codes) ==
    (List.range 648).filter fun c => decide (valid σ (decode c))

private theorem index_eq {σ : Sector} {codes n : ℕ} (h : indexing σ codes n = true) :
    (List.range n).map (unpack codes) =
      (List.range 648).filter fun c => decide (valid σ (decode c)) :=
  eq_of_beq h

theorem indexed_valid {σ : Sector} {codes n : ℕ} (h : indexing σ codes n = true) (i : Fin n) :
    valid σ (keyAt codes i.val) := by
  have hm : unpack codes i.val ∈ (List.range n).map (unpack codes) :=
    List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  rw [index_eq h] at hm
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem indexed {σ : Sector} {codes n : ℕ} (h : indexing σ codes n = true) (i : Fin n) :
    inCore (keyAt codes i.val).1 :=
  (indexed_valid h i).1

private theorem encode {u : Key} (hu : inCore u.1) : ∃ c < 648, decode c = u := by
  obtain ⟨k, a⟩ := u
  have coord (i : Fin 3) : 0 ≤ k i ∧ k i ≤ 5 := by
    have hlo : 0 ≤ k i := hu.1 i
    have hhi : (k i).natAbs ≤ 5 := le_of_not_gt fun h => hu.2.2 ⟨i, h⟩
    omega
  have h₀ := coord 0
  have h₁ := coord 1
  have h₂ := coord 2
  refine ⟨(k 0).toNat * 108 + (k 1).toNat * 18 + (k 2).toNat * 3 + a.val, by omega, ?_⟩
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [decode] <;> omega
  · apply Fin.ext
    simp only [decode]
    omega

private theorem covers {σ : Sector} {codes n : ℕ} (h : indexing σ codes n = true)
    {u : Key} (hu : valid σ u) : ∃ i : Fin n, keyAt codes i.val = u := by
  obtain ⟨c, hc, he⟩ := encode hu.1
  have hm : c ∈ (List.range n).map (unpack codes) := by
    rw [index_eq h]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hc, decide_eq_true (he.symm ▸ hu)⟩
  obtain ⟨i, hi, hd⟩ := List.mem_map.mp hm
  exact ⟨⟨i, List.mem_range.mp hi⟩, (congrArg decode hd).trans he⟩

/-- The order check fixes both the labels and their multiplicities. -/
noncomputable def validOrder {σ : Sector} {codes n : ℕ} (h : indexing σ codes n = true) :
    Fin n ≃ {u // valid σ u} := by
  refine Equiv.ofBijective (fun i => ⟨keyAt codes i.val, indexed_valid h i⟩) ⟨?_, ?_⟩
  · intro i j eq
    have same : decode (unpack codes i.val) = decode (unpack codes j.val) :=
      congrArg Subtype.val eq
    have hx := congrArg (fun u : Key => u.1 0) same
    have hy := congrArg (fun u : Key => u.1 1) same
    have hz := congrArg (fun u : Key => u.1 2) same
    have ha := congrArg (fun u : Key => u.2.val) same
    simp [decode] at hx hy hz ha
    have radix (x : ℕ) : x / 18 / 6 = x / 108 ∧ x / 3 / 6 = x / 18 := by
      simp [Nat.div_div_eq_div_mul]
    have hi := radix (unpack codes i.val)
    have hj := radix (unpack codes j.val)
    have unique : ((List.range n).map (unpack codes)).Nodup := by
      rw [index_eq h]
      exact List.nodup_range.filter _
    exact Fin.ext ((List.nodup_map_iff_inj_on List.nodup_range).mp unique i.val
      (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt) (by omega))
  · intro u
    obtain ⟨i, hi⟩ := covers h u.property
    exact ⟨i, Subtype.ext hi⟩

/-- Extend the coefficients on an arbitrary finite subset by zero. -/
theorem positive_of_indexed {σ : Sector} {codes n : ℕ} (h : indexing σ codes n = true)
    (hp : ∀ x : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, coeff (keyAt codes i.val) (keyAt codes j.val) * x i * x j) :
    Positive σ := by
  intro S hS x
  let key := fun i : Fin n => keyAt codes i.val
  have lift : ∀ u ∈ S, ∃ i : Fin n, key i = u := fun u hu => covers h (hS u hu)
  choose r hr using lift
  let T := S.attach.image fun u => r u.1 u.2
  let y := fun i => if i ∈ T then x (key i) else 0
  have transfer (f : Key → ℝ) : (∑ i, f (key i) * y i) = ∑ u ∈ S, f u * x u := by
    simp only [y, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    symm
    refine Finset.sum_bij (fun u hu => r u hu) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
    · intro u hu v hv e
      exact (hr u hu).symm.trans ((congrArg key e).trans (hr v hv))
    · intro i hi
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨u.1, u.2, rfl⟩
    · intro u hu
      rw [hr u hu]
  refine (hp y).trans_eq ?_
  calc
    _ = ∑ i, (∑ v ∈ S, coeff (key i) v * x v) * y i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← transfer (coeff (key i)), Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
    _ = ∑ u ∈ S, (∑ v ∈ S, coeff u v * x v) * x u :=
      transfer (fun u => ∑ v ∈ S, coeff u v * x v)
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => mul_right_comm _ _ _

end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.indexed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.indexed

/-- info: 'Navier.CyclicTail.Lattice.Five.positive_of_indexed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.positive_of_indexed
