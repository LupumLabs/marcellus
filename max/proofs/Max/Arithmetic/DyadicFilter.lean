import Max.Arithmetic.DyadicDeletionExact

/-!
# Quadratic filters and the cost of pooling them

Replace the quadratic correction by any polynomial in forward differences.
In the deletion regime all these choices have the same index. Their common
low coefficients count exactly how much index survives mixing columns.
-/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial Submodule

set_option autoImplicit false

noncomputable section

section Cyclic

variable {E : Type*} [AddCommGroup E] [Module Binary E]
    {s : End Binary E} {b : E} {P : Submodule Binary E} {m : ℕ}

private theorem stable_pow (hs : P ≤ P.comap s) {v : E} (hv : v ∈ P) (j : ℕ) :
    (s ^ j) v ∈ P := by
  induction j with
  | zero => simpa using hv
  | succ j ih => rw [pow_succ', End.mul_apply]; exact hs ih

private theorem polynomial_mem (hs : P ≤ P.comap s) (hb : b ∈ P) (F : Binary[X]) :
    aeval s F b ∈ P := by
  induction F using Polynomial.induction_on' with
  | add F G hf hg => rw [map_add, LinearMap.add_apply]; exact P.add_mem hf hg
  | monomial j c =>
    rw [aeval_monomial, End.mul_apply, algebraMap_end_apply]
    exact P.smul_mem c (stable_pow hs hb j)

private theorem commute_pow (F : Binary[X]) (j : ℕ) :
    (s ^ j) (aeval s F b) = aeval s F ((s ^ j) b) := by
  have h := congrArg (aeval s) (mul_comm (X ^ j) F)
  rw [map_mul, map_mul, map_pow, aeval_X] at h
  rw [← End.mul_apply, h, End.mul_apply]

/-- Strip one tap at a time. The last live iterate detects the constant term. -/
private theorem taps (hs : P ≤ P.comap s) (hit : ∀ j, m ≤ j ↔ (s ^ j) b ∈ P)
    (F : Binary[X]) : aeval s F b ∈ P ↔ ∀ i < m, F.coeff i = 0 := by
  induction m generalizing b F with
  | zero =>
    exact iff_of_true (polynomial_mem hs (by simpa using (hit 0).mp le_rfl) F) (by simp)
  | succ m ih =>
    have he : aeval s F b = aeval s F.divX (s b) + F.coeff 0 • b := by
      conv_lhs => rw [← X_mul_divX_add F, mul_comm]
      rw [map_add, LinearMap.add_apply, map_mul, aeval_X, End.mul_apply, aeval_C,
        algebraMap_end_apply]
    have next (j : ℕ) : m ≤ j ↔ (s ^ j) (s b) ∈ P := by
      rw [← End.mul_apply, ← pow_succ, ← hit, Nat.succ_le_succ_iff]
    have tail := ih next F.divX
    rw [he]
    constructor
    · intro hv
      have last := stable_pow hs hv m
      rw [map_add, commute_pow, ← End.mul_apply (s ^ m) s, ← pow_succ, map_smul] at last
      have h₀ := (P.add_mem_iff_right (polynomial_mem hs ((hit _).mp le_rfl) F.divX)).mp last
      have hc : F.coeff 0 = 0 := by
        rcases (show ∀ c : Binary, c = 0 ∨ c = 1 by decide) (F.coeff 0) with h | h
        · exact h
        rw [h, one_smul, ← hit] at h₀
        omega
      rw [hc, zero_smul, add_zero] at hv
      rintro (_ | i) hi
      · exact hc
      simpa only [coeff_divX] using tail.mp hv i (by omega)
    intro hf
    rw [hf 0 (by omega), zero_smul, add_zero, tail]
    intro i hi
    rw [coeff_divX]
    exact hf _ (by omega)

end Cyclic

variable {n V k : ℕ} {h : ℤ}

def filtered (n : ℕ) (h : ℤ) (F : Binary[X]) : Q n h :=
  alpha n h + aeval (delta n h) F (beta n h)

def channel (n : ℕ) (h : ℤ) (F : Binary[X]) : Submodule Binary (Q n h) :=
  orbit (delta n h) (filtered n h F)

private theorem generates (F : Binary[X]) :
    channel n h F ⊔ orbit (delta n h) (beta n h) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← generated n h, sup_le_iff]
  refine ⟨?_, le_sup_right⟩
  rw [orbit_le]
  intro j
  have hb := polynomial_mem (orbit_stable (s := delta n h) (beta n h)) (self_mem _ _) F
  exact mem_sup.mpr ⟨_, pow_mem _ (filtered n h F) j, _,
    neg_mem (pow_mem_orbit _ _ hb j), by simp [filtered]⟩

theorem channel_cost_le (F : Binary[X]) :
    finrank Binary (Q n h ⧸ channel n h F) ≤ q n h := by
  rw [quotient_length_iff (generates F) (dies_all _) (orbit_stable _), q, dies_at _ _ (dies_all _)]
  exact zero_mem _

theorem channel_zero : channel n h 0 = span Binary (Set.range (residue n h 1)) := by
  simp [channel, filtered, linear_space]

theorem channel_one : channel n h 1 =
    span Binary (Set.range fun x => residue n h 1 x + residue n h 2 x) := by
  simp [channel, filtered, coupled_space]

private theorem constant_cost (F : Binary[X]) :
    finrank Binary (Q n h ⧸ channel n h (C (F.coeff 0))) =
      if F.coeff 0 = 0 then simplified n h else coupled n h := by
  rcases (show ∀ c : Binary, c = 0 ∨ c = 1 by decide) (F.coeff 0) with hc | hc
  · rw [hc, map_zero, channel_zero, if_pos rfl]; rfl
  rw [hc, map_one, channel_one, if_neg one_ne_zero]; rfl

/-- At odd orders the coupled column already has the largest possible cost. -/
private theorem odd_cost (ho : Odd n) : coupled n 8 = n := by
  have one : coupled 1 8 ≤ 1 := by
    rw [coupled, ← channel_one]
    exact (channel_cost_le _).trans (q_le _ _)
  have := three_cost (n := 1) le_rfl
  have odd : n % 2 = 1 := Nat.odd_iff.mp ho
  have he := (cost_remainder (V := 3) le_rfl n).2
  change coupled n 8 = 2 * (n / 2) + coupled (n % 2) 8 at he
  rw [odd] at he
  omega

/-- Higher taps vanish on the last quadratic iterate. Only the constant
term can affect the index, even at the exceptional depth. -/
theorem channel_cost (hn : 1 ≤ n) (hv : 3 ≤ V) (F : Binary[X]) :
    finrank Binary (Q n (2 ^ V) ⧸ channel n (2 ^ V) F) =
      if F.coeff 0 = 0 then simplified n (2 ^ V) else coupled n (2 ^ V) := by
  let h : ℤ := 2 ^ V
  let s := delta n h
  let b := beta n h
  let A := filtered n h (C (F.coeff 0))
  let B := filtered n h F
  have same (j : ℕ) (hj : q n h ≤ j + 1) : (s ^ j) B = (s ^ j) A := by
    have hz : (s ^ (j + 1)) b = 0 := (length_le_iff _ _ (dies_all _) _).mp hj
    change (s ^ j) (alpha n h + aeval s F b) = (s ^ j) (alpha n h + aeval s (C _) b)
    rw [map_add, map_add, commute_pow, commute_pow]
    conv_lhs => rw [← X_mul_divX_add F, mul_comm]
    rw [map_add, LinearMap.add_apply, map_mul, aeval_X, End.mul_apply,
      ← End.mul_apply s (s ^ j), ← pow_succ', hz, map_zero, zero_add]
  have eq := constant_cost (n := n) (h := h) F
  have a := (channel n h (C (F.coeff 0))).finrank_quotient_add_finrank
  have c := (channel n h F).finrank_quotient_add_finrank
  change _ + length s A = _ at a
  change _ + length s B = _ at c
  rw [← constant_cost]
  change finrank Binary (Q n h ⧸ channel n h F) =
    finrank Binary (Q n h ⧸ channel n h (C (F.coeff 0)))
  have cases : q n h ≤ length s A ∨
      (q n h ≤ length s A + 1 ∧ finrank Binary (Q n h ⧸ channel n h (C (F.coeff 0))) = n) := by
    rw [eq] at a ⊢
    have hp := simplified_add n h
    rcases hv.eq_or_lt with rfl | ht
    · have h₁ : p n h = n := (three_axes hn).1
      have h₂ : q n h = n := (three_axes hn).2
      have hc : coupled n h = simplified n h + n % 2 := three_cost hn
      by_cases zero : F.coeff 0 = 0
      · rw [if_pos zero] at a
        exact .inl (by omega)
      rw [if_neg zero] at a ⊢
      rcases Nat.even_or_odd n with he | ho
      · rw [Nat.even_iff.mp he] at hc
        exact .inl (by omega)
      exact .inr ⟨by omega, odd_cost ho⟩
    have hd : simplified n h = coupled n h := deletion_cost hn ht
    have := ((deletion_iff n h).mp hd).1
    rw [← hd, ite_self] at a
    exact .inl (by omega)
  have ha := dies_at _ _ (show Dies s A from dies_all _)
  have bound : q n h ≤ length s A + 1 := by omega
  have hl := (length_le_iff _ _ (show Dies s B from dies_all _) _).mpr
    ((same _ bound).trans ha)
  rcases cases with live | full
  · by_contra ne
    let j := length s A - 1
    have hz := (length_le_iff _ _ (show Dies s B from dies_all _) j).mp (by omega)
    rw [same j (by omega), ← length_le_iff _ _ (show Dies s A from dies_all _)] at hz
    omega
  have := (channel_cost_le (n := n) (h := h) F).trans (q_le _ _)
  omega

private theorem channel_le_iff {P : Submodule Binary (Q n h)} {F : Binary[X]}
    (hs : P ≤ P.comap (delta n h)) (hf : channel n h F ≤ P)
    (hit : ∀ j, k ≤ j ↔ (delta n h ^ j) (beta n h) ∈ P) (G : Binary[X]) :
    channel n h G ≤ P ↔ ∀ i < k, G.coeff i = F.coeff i := by
  have hm : filtered n h F ∈ P := hf (self_mem _ _)
  have eq : filtered n h G - filtered n h F = aeval (delta n h) (G - F) (beta n h) := by
    rw [filtered, filtered, add_sub_add_left_eq_sub, map_sub, LinearMap.sub_apply]
  rw [show channel n h G ≤ P ↔ filtered n h G ∈ P from
    ⟨fun hl => hl (self_mem _ _), fun hg => (orbit_le _ _).mpr (stable_pow hs hg)⟩,
    ← P.sub_mem_iff_left hm, eq, taps hs hit]
  simp only [coeff_sub, sub_eq_zero]

theorem channel_subset (F G : Binary[X]) :
    channel n h G ≤ channel n h F ↔
      ∀ i < finrank Binary (Q n h ⧸ channel n h F), G.coeff i = F.coeff i :=
  channel_le_iff (orbit_stable _) le_rfl
    (fun _ => quotient_length_iff (generates F) (dies_all _) (orbit_stable _)) G

variable {ι : Type*}

/-- Pooling any nonempty family retains one bit per common initial
coefficient, capped at the cost of a single channel. -/
theorem pool_cost (f : ι → Binary[X]) (a : ι) :
    k ≤ finrank Binary (Q n h ⧸ ⨆ i, channel n h (f i)) ↔
      k ≤ finrank Binary (Q n h ⧸ channel n h (f a)) ∧
        ∀ i j, j < k → (f i).coeff j = (f a).coeff j := by
  let s := delta n h
  let A := channel n h (f a)
  let P := ⨆ i, channel n h (f i)
  have ha : A ≤ P := le_iSup (fun i => channel n h (f i)) a
  have hs : P ≤ P.comap s := by
    apply iSup_le
    intro i
    exact (orbit_stable _).trans (comap_mono (le_iSup (fun i => channel n h (f i)) i))
  have hg : P ⊔ orbit s (beta n h) = ⊤ :=
    eq_top_iff.mpr ((generates (f a)).symm.le.trans (sup_le_sup ha le_rfl))
  have hit (j : ℕ) : finrank Binary (Q n h ⧸ P) ≤ j ↔ (s ^ j) (beta n h) ∈ P :=
    quotient_length_iff hg (dies_all _) hs
  have base (j : ℕ) : finrank Binary (Q n h ⧸ A) ≤ j ↔ (s ^ j) (beta n h) ∈ A :=
    quotient_length_iff (generates _) (dies_all _) (orbit_stable _)
  constructor
  · intro hk
    refine ⟨hk.trans ((hit _).mpr (ha ((base _).mp le_rfl))), ?_⟩
    intro i j hj
    exact (channel_le_iff hs ha hit (f i)).mp (le_iSup (fun i => channel n h (f i)) i)
      j (hj.trans_le hk)
  rintro ⟨hk, hc⟩
  change k ≤ finrank Binary (Q n h ⧸ A) at hk
  let d := finrank Binary (Q n h ⧸ A) - k
  -- Pull back the reference channel to leave exactly k quadratic iterates.
  let B := A.comap (s ^ d)
  have stableB : B ≤ B.comap s := by
    intro x hx
    rw [mem_comap, mem_comap, ← End.mul_apply, ← pow_succ, pow_succ', End.mul_apply]
    exact orbit_stable _ hx
  have hitB (j : ℕ) : k ≤ j ↔ (s ^ j) (beta n h) ∈ B := by
    rw [mem_comap, ← End.mul_apply, ← pow_add, ← base]
    omega
  have sub : P ≤ B := by
    apply iSup_le
    intro i
    have ab : A ≤ B := fun _ hx => stable_pow (orbit_stable _) hx d
    exact (channel_le_iff stableB ab hitB _).mpr (hc i)
  exact (hitB _).mpr (sub ((hit _).mp le_rfl))

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
