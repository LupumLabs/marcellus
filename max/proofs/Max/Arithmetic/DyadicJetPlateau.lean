import Max.Arithmetic.DyadicPlateau

/-!. The last branch separator determines the first stable determinant
depth once its exponent clears the cost of the middle branch. -/

namespace Max.Arithmetic.DyadicJetEndpoint

open Polynomial Submodule Matrix DyadicBlock DyadicPencil DyadicPencil.Evaluation
  DyadicPencil.Evaluation.Deletion

set_option autoImplicit false

noncomputable section

variable {n S V : ℕ}

private def values (n : ℕ) := span ℤ (Set.range (column n 0 0))

private def enlarged (n V : ℕ) := span ℤ (Set.range (listColumn n (2 ^ V) false))

private theorem index_enlarged (hn : 1 ≤ n) (hv : 4 ≤ V) (k : ℕ) :
    (2 : ℤ) ^ k ∣ (Nat.card (Space n ⧸ enlarged n V) : ℤ) ↔ k ≤ actualDepth n V := by
  rw [enlarged, list_index, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, if_neg (by decide),
    ← ambientIndex, depth_iff_index hn (by omega), deletion_cost hn hv]
  rfl

/-- If both indices have the same dyadic valuation, the relative index is odd.
It sends every simplified column back to the integral value span. -/
private theorem odd_multiple (hn : 1 ≤ n) (hv : 4 ≤ V)
    (he : actualDepth n V = plateau n) {v : Space n} (hm : v ∈ enlarged n V) :
    ∃ a : ℤ, Odd a ∧ a • v ∈ values n := by
  let H := (values n).toAddSubgroup
  let K := (enlarged n V).toAddSubgroup
  have hl : H ≤ K := by
    change values n ≤ enlarged n V
    rw [values, span_le, Set.range_subset_iff]
    exact fun x => subset_span ⟨(0, x), rfl⟩
  refine ⟨↑(H.relIndex K), ?_, ?_⟩
  · by_contra ho
    have hd : (2 : ℤ) ∣ ↑(H.relIndex K) := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp ho)
    have hk : (2 : ℤ) ^ plateau n ∣ ↑K.index :=
      (index_enlarged hn hv _).mpr he.ge
    have h := mul_dvd_mul hk hd
    rw [← pow_succ, mul_comm (K.index : ℤ), ← Nat.cast_mul, AddSubgroup.relIndex_mul_index hl] at h
    exact Nat.not_succ_le_self (plateau n) ((value_index n hn _).mp h)
  · rw [natCast_zsmul]
    have h := (H.addSubgroupOf K).nsmul_index_mem (⟨v, hm⟩ : K)
    change ((↑((H.addSubgroupOf K).index • (⟨v, hm⟩ : K))) : Space n) ∈ H at h
    rw [AddSubgroup.coe_nsmul] at h
    exact h

private theorem plateau_of_multiple (hn : 1 ≤ n) (hv : 4 ≤ V) {a : ℤ} (ha : Odd a)
    (hl : a • column n (2 ^ V) 1 0 ∈ values n)
    (hq : a • column n (2 ^ V) 2 0 ∈ values n) : actualDepth n V = plateau n := by
  have ht (u : Fin 3) (hu : a • column n (2 ^ V) u 0 ∈ values n) (x : ℕ) :
      a • column n (2 ^ V) u x ∈ values n := by
    induction x with
    | zero => exact hu
    | succ x ih => rw [← translate_column, ← map_smul]; exact translate_value n ih
  have hs : enlarged n V ≤ (values n).comap (a • LinearMap.id) := by
    rw [enlarged, span_le, Set.range_subset_iff]
    rintro ⟨u, x⟩
    change a • listColumn n (2 ^ V) false (u, x) ∈ values n
    fin_cases u
    · exact (values n).smul_mem _ (subset_span (Set.mem_range_self x))
    · exact ht 1 hl x
    · change a • (column n (2 ^ V) 2 x + column n (2 ^ V) 2 x) ∈ values n
      rw [smul_add]
      exact (values n).add_mem (ht 2 hq x) (ht 2 hq x)
  apply le_antisymm (actual_le_plateau hn (by omega))
  rw [← index_enlarged hn hv, index_iff]
  intro v hm
  have hd : (2 : ℤ) ^ plateau n ∣ (a • (Matrix.of v)).det :=
    (index_iff (values n) _).mp ((value_index n hn _).mpr le_rfl) _ (fun i => hs (hm i))
  rw [det_smul] at hd
  have hc : IsCoprime (2 : ℤ) a := by
    obtain ⟨b, rfl⟩ := ha
    exact ⟨-b, 1, by ring⟩
  exact hc.pow.dvd_of_dvd_mul_left hd

private theorem values_iff {v : Space n} {f : Fin 3 → ℤ[X]} (hv : Represents n v f) :
    v ∈ values n ↔ ∃ P : ℤ[X], ∀ j, (X - C (node j)) ^ n ∣ P - f j := by
  constructor
  · intro hm
    have hr : ∃ P : ℤ[X], Represents n v (fun _ => P) := by
      clear hv
      unfold values at hm
      induction hm using span_induction with
      | mem w hw =>
        obtain ⟨x, rfl⟩ := hw
        exact ⟨(X + 1) ^ x, (represents_column n 0 0 x).congr fun _ => by simp [weight]⟩
      | zero => exact ⟨0, fun i j => by simp [jet]⟩
      | add u w _ _ hu hw =>
        obtain ⟨P, hp⟩ := hu
        obtain ⟨Q, hq⟩ := hw
        exact ⟨P + Q, hp.add hq⟩
      | smul c u _ hu =>
        obtain ⟨P, hp⟩ := hu
        exact ⟨C c * P, hp.scale c⟩
    obtain ⟨P, hp⟩ := hr
    exact ⟨P, (hp.eq_iff hv).mp rfl⟩
  · rintro ⟨P, hp⟩
    have hj : Represents n (jet n P) (fun _ => P) := fun _ _ => rfl
    rw [← (hj.eq_iff hv).mpr hp]
    exact jet_mem n P

private def branch (n : ℕ) (j : Fin 3) (h : ℤ) : Space n :=
  fun i => (0 : ℤ) ^ i.1.val * (if i.2 = j then h else 0)

private theorem branch_rep (j : Fin 3) (h a : ℤ) :
    Represents n (a • branch n j h) (fun l => if l = j then C (h * a) else 0) := by
  intro i l
  by_cases hl : l = j <;> simp [hl, branch, jet, column, weight]
  ring

private theorem middle_mem (hn : 1 ≤ n) (hv : 9 * n - 3 ≤ V) :
    ∃ a : ℤ, Odd a ∧ a • branch n 1 (2 ^ V) ∈ values n := by
  obtain ⟨a, ha, P, hp⟩ := middle_separator hn hv
  refine ⟨a, ha, (values_iff (branch_rep _ _ a)).mpr ⟨X ^ n * (X - C 80) ^ n * P, ?_⟩⟩
  intro j
  fin_cases j <;> simp (config := { decide := true }) [node]
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · simpa using hp
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

private theorem last_mem (q : ℕ) (a : ℤ) :
    a • branch n 2 (2 ^ q) ∈ values n ↔
      ∃ P : ℤ[X], (X - C 80) ^ n ∣ X ^ n * (X - C 8) ^ n * P - C (2 ^ q * a) := by
  rw [values_iff (branch_rep _ _ a)]
  constructor
  · rintro ⟨P, hp⟩
    have h₀ := hp 0
    have h₁ := hp 1
    have h₂ := hp 2
    simp (config := { decide := true }) [node] at h₀ h₁ h₂
    obtain ⟨R, rfl⟩ := h₀
    have hne : ¬X - C (8 : ℤ) ∣ X ^ n := by
      rw [dvd_iff_isRoot, IsRoot.def]
      simp
    obtain ⟨T, rfl⟩ := (prime_X_sub_C (8 : ℤ)).pow_dvd_of_dvd_mul_left n hne h₁
    exact ⟨T, by simpa [mul_assoc] using h₂⟩
  · rintro ⟨P, hp⟩
    refine ⟨X ^ n * (X - C 8) ^ n * P, ?_⟩
    intro j
    fin_cases j <;> simp (config := { decide := true }) [node]
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · simpa using hp

private theorem linear_column :
    column n (2 ^ V) 1 0 = branch n 1 (2 ^ V) + branch n 2 (2 ^ (V + 1)) := by
  funext ⟨i,j⟩
  fin_cases j <;> simp (config := { decide := true }) [column, weight, branch, pow_succ]

private theorem quadratic_column (hv : 1 ≤ V) :
    column n (2 ^ V) 2 0 = (2 ^ (V - 1) : ℤ) • branch n 2 (2 ^ (V + 1)) := by
  have he : (2 ^ V : ℤ) ^ 2 = 2 ^ (V - 1) * 2 ^ (V + 1) := by
    rw [← pow_mul, ← pow_add, show V * 2 = V - 1 + (V + 1) by omega]
  funext ⟨i,j⟩
  simp [column, weight, branch, he]
  split <;> ring

private theorem high_plateau (hn : 2 ≤ n) (hv : 9 * n - 3 ≤ V) :
    actualDepth n V = plateau n ↔
      ∃ a : ℤ, Odd a ∧ ∃ P : ℤ[X],
        (X - C 80) ^ n ∣ X ^ n * (X - C 8) ^ n * P - C (2 ^ (V + 1) * a) := by
  have hn' : 1 ≤ n := by omega
  have hv' : 4 ≤ V := by omega
  obtain ⟨b, hb, hm⟩ := middle_mem hn' hv
  constructor
  · intro he
    have hl : column n (2 ^ V) 1 0 ∈ enlarged n V := subset_span ⟨(1, 0), rfl⟩
    obtain ⟨a, ha, ha'⟩ := odd_multiple hn' hv' he hl
    refine ⟨a * b, ha.mul hb, (last_mem _ _).mp ?_⟩
    have h := (values n).smul_mem b ha'
    rw [← mul_smul, mul_comm b, linear_column, smul_add] at h
    exact ((values n).add_mem_iff_right (by rw [mul_smul]; exact (values n).smul_mem a hm)).mp h
  · rintro ⟨a, ha, hp⟩
    have ht := (values n).smul_mem b ((last_mem (n := n) (V + 1) a).mpr hp)
    rw [← mul_smul, mul_comm b] at ht
    apply plateau_of_multiple hn' hv' (ha.mul hb)
    · rw [linear_column, smul_add]
      exact (values n).add_mem (by rw [mul_smul]; exact (values n).smul_mem a hm) ht
    · rw [quadratic_column (by omega), smul_comm]
      exact (values n).smul_mem _ ht

/-- If the middle branch is already integral at depth `S - 1`, a last
projector of exact exponent `S + 1` makes `S` the first stable depth. -/
theorem plateau_iff_of_separator (hn : 2 ≤ n) (hv : 3 ≤ V) (hs : 9 * n - 3 < S)
    (sep : ∀ q : ℕ, (∃ a : ℤ, Odd a ∧ ∃ P : ℤ[X],
      (X - C 80) ^ n ∣ X ^ n * (X - C 8) ^ n * P - C (2 ^ q * a)) ↔ S + 1 ≤ q) :
    actualDepth n V = plateau n ↔ S ≤ V := by
  by_cases h : 9 * n - 3 ≤ V
  · rw [high_plateau hn h, sep, Nat.succ_le_succ_iff]
  refine iff_of_false (fun he => ?_) (by omega)
  have ht (W : ℕ) (hw : V ≤ W) : actualDepth n W = plateau n := by
    induction W, hw using Nat.le_induction with
    | base => exact he
    | succ W hw ih => exact ((flat_iff (by omega) (by omega)).mpr ih).trans ih
  have hp := ht (9 * n - 3) (by omega)
  rw [high_plateau hn le_rfl, sep] at hp
  omega

end
end Max.Arithmetic.DyadicJetEndpoint
