import Max.Arithmetic.DyadicPencilIndex
import Max.Arithmetic.DyadicJetBound

/-!. The binary quotient computes the endpoint costs of the actual
determinant profiles at slope nine. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation

open Module Submodule Matrix DyadicBlock DyadicExchange DyadicFrontier

set_option autoImplicit false

noncomputable section

variable (n : ℕ) (h : ℤ)

/-- The additive ordinate grid. -/
def point (p : ℕ × ℕ) : Space n :=
  fun i => (p.1 : ℤ) ^ i.1.val * (9 ^ p.1 * (1 + h * p.2)) ^ i.2.val

theorem point_eq (x z : ℕ) :
    point n h (x,z) = column n h 0 x + (z : ℤ) • (middle n h true x).val +
      ((z : ℤ) * (z - 1)) • column n h 2 x := by
  funext ⟨i,j⟩
  simp only [point, mul_pow, middle, if_true,
    generator, column, Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← pow_mul, Nat.mul_comm x, pow_mul]
  fin_cases j <;> simp (config := { decide := true }) [weight] <;> ring

theorem point_span :
    span ℤ (Set.range (point n h)) = span ℤ (Set.range (listColumn n h true)) := by
  let N := span ℤ (Set.range (listColumn n h true))
  let M := span ℤ (Set.range (point n h))
  have hp (x z : ℕ) : point n h (x, z) ∈ M := subset_span (Set.mem_range_self _)
  have h0 (x : ℕ) : column n h 0 x ∈ M := by simpa [point_eq] using hp x 0
  have h1 (x : ℕ) : (middle n h true x).val ∈ M := by
    simpa [point_eq] using M.sub_mem (hp x 1) (h0 x)
  have h2 (x : ℕ) : column n h 2 x + column n h 2 x ∈ M := by
    have hf := M.sub_mem (hp x 2) (M.add_mem (h0 x) (M.smul_mem (2 : ℤ) (h1 x)))
    norm_num [point_eq, two_smul] at hf
    exact hf
  apply le_antisymm
  · rw [span_le, Set.range_subset_iff]
    rintro ⟨x,z⟩
    rw [point_eq]
    have h0' : column n h 0 x ∈ N := subset_span ⟨(0,x), rfl⟩
    have h1' : (middle n h true x).val ∈ N := subset_span ⟨(1,x), rfl⟩
    have h2' : column n h 2 x + column n h 2 x ∈ N := subset_span ⟨(2,x), rfl⟩
    obtain ⟨c,hc⟩ := Int.two_dvd_mul_add_one ((z : ℤ) - 1)
    rw [sub_add_cancel, mul_comm] at hc
    rw [hc, mul_comm, mul_smul, two_smul]
    exact N.add_mem (N.add_mem h0' (N.smul_mem _ h1')) (N.smul_mem c h2')
  · rw [span_le, Set.range_subset_iff]
    rintro ⟨u,x⟩
    fin_cases u
    · exact h0 x
    · exact h1 x
    · exact h2 x

/-- A dyadic determinant threshold for either of the two lists. -/
def ListBound (b : Bool) (k : ℕ) : Prop :=
  ∀ f : Index n → Fin 3 × ℕ, (2 : ℤ)^k ∣
    (Matrix.of fun i j => listColumn n h b (f j) i).det

def ambientIndex : ℕ := Nat.card (Space n ⧸ lattice n h)

theorem listBound_iff (b : Bool) (k : ℕ) :
    ListBound n h b k ↔
    (2 : ℤ)^k ∣ 2 ^ (if b then coupled n h else simplified n h) * (ambientIndex n h : ℤ) := by
  have ht := minors_iff (listColumn n h b) ((2 : ℤ) ^ k)
  rw [list_index, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ht
  rw [← show (∀ x : Index n → Fin 3 × ℕ, (2 : ℤ) ^ k ∣
        (Matrix.of fun i => listColumn n h b (x i)).det) ↔ ListBound n h b k from by
    apply forall_congr'
    intro x
    rw [← det_transpose]
    rfl]
  exact ht

variable {n} {V k : ℕ} {U : ℤ}

theorem actual_iff (hv : 2 ≤ V) (hu : depth (U - 1) = V) :
    Bound n (unit 9 U) k ↔ ListBound n (2 ^ V) true k := by
  let f := fun x z : ℕ => (9 : ℤ) ^ x * (1 + 2 ^ V * z)
  have odd (x : ℕ) : Odd ((9 : ℤ) ^ x) := (show Odd (9 : ℤ) by decide).pow
  have he : Bound n (unit 9 U) k ↔ Bound n f k := by
    apply DyadicBlock.congr
    intro x a
    have hs (z j : ℕ) : ∃ c : ℤ, Odd c ∧ f x (z + 2 ^ j) - f x z = 2 ^ (V + j) * c := by
      refine ⟨_, odd x, ?_⟩
      simp only [f, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      ring
    unfold unit
    rw [DyadicLinearCoset.powers hv hu (odd x), DyadicLinearCoset.lift_bits _ hs]
    simp [f]
  have hm := minors_iff (point n (2 ^ V)) ((2 : ℤ) ^ k)
  rw [point_span, list_index, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hm
  rw [he, listBound_iff]
  apply Iff.trans _ hm
  constructor
  · intro H x
    rw [← det_transpose]
    exact H (fun j => (x j).1) (fun j => (x j).2)
  · intro H x z
    rw [← det_transpose]
    exact H (fun i => (x i,z i))

theorem ambient_ne_zero (hn : 1 ≤ n) (hv : 3 ≤ V) : ambientIndex n (2 ^ V) ≠ 0 := by
  intro he
  let k := constantDepth n V + 1
  have hu : depth (1 + (2 : ℤ) ^ V - 1) = V := by
    rw [add_sub_cancel_left]
    exact (depth_iff _ _).mpr ⟨1, odd_one, (mul_one _).symm⟩
  have hb : Bound n (unit 9 (1 + 2 ^ V)) k := by
    rw [actual_iff (by omega) hu, listBound_iff, he, Nat.cast_zero, mul_zero]
    exact dvd_zero _
  rcases hv.eq_or_lt with he | ht
  · subst V
    have := (absorbed_iff hn (by decide : 2 ≤ 3) (by decide) hu k).mp hb
    exact Nat.not_succ_le_self _ this
  · have := nine_upper hn ht hu hb
    unfold k at this
    omega

def ambientDepth (n V : ℕ) := padicValNat 2 (ambientIndex n (2 ^ V))

theorem depth_iff_index (hn : 1 ≤ n) (hv : 3 ≤ V) (a : ℕ) :
    (2 : ℤ)^k ∣ 2 ^ a * (ambientIndex n (2 ^ V) : ℤ) ↔ k ≤ ambientDepth n V + a := by
  have hI : depth (ambientIndex n (2 ^ V) : ℤ) = (ambientDepth n V : ℕ∞) := by
    simp [depth, ambientDepth, ambient_ne_zero hn hv]
  have ha : depth (2 ^ a) = a := (depth_iff _ _).mpr ⟨1, odd_one, (mul_one _).symm⟩
  rw [pow_dvd_iff_le_emultiplicity, ← depth_eq, depth_mul, hI, ha, add_comm (a : ℕ∞),
    ← ENat.coe_add, ENat.coe_le_coe]

/-- Exact determinant threshold in the original natural grid. -/
theorem actual_threshold (hn : 1 ≤ n) (hv : 3 ≤ V) (hu : depth (U - 1) = V) :
    Bound n (unit 9 U) k ↔ k ≤ ambientDepth n V + coupled n (2 ^ V) := by
  rw [actual_iff (by omega) hu, listBound_iff, depth_iff_index hn hv]
  rfl

theorem simplified_threshold (hn : 1 ≤ n) (hv : 3 ≤ V) :
    ListBound n (2 ^ V) false k ↔ k ≤ ambientDepth n V + simplified n (2 ^ V) := by
  rw [listBound_iff, depth_iff_index hn hv]
  rfl

/-- Deleting the coupled quadratic term preserves *all* determinant
divisibility tests precisely under the two rank conditions. -/
theorem deletion (hn : 1 ≤ n) (hv : 3 ≤ V) (hu : depth (U - 1) = V) :
    (∀ k, Bound n (unit 9 U) k ↔ ListBound n (2 ^ V) false k) ↔
      q n (2 ^ V) ≤ p n (2 ^ V) ∧
        (p n (2 ^ V) = q n (2 ^ V) → 0 < p n (2 ^ V) →
          finrank Binary (Q n (2 ^ V)) = 2 * p n (2 ^ V)) := by
  simp only [actual_threshold hn hv hu, simplified_threshold hn hv, ← deletion_iff]
  constructor
  · intro he
    have h1 := (he _).mp le_rfl
    have h2 := (he _).mpr le_rfl
    omega
  · intro he k
    rw [he]

end
end Max.Arithmetic.DyadicPencil.Evaluation
