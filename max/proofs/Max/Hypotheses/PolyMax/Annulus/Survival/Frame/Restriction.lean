import Max.Hypotheses.PolyMax.Annulus.Survival.Frame.Packing

/-! # Finding a set of labels with few small evaluations

Whenever a normalized row is small on a substantial fraction of the current
labels, restrict to that fraction. Store a sum of the successive rows with
digits in an alphabet of size K. A label witnessing the last differing digit
separates any two sums, so a bound on packing in the row space stops the process.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Frame

open Finset Module

set_option autoImplicit false
noncomputable section

variable {n A d K : ℕ} {X : ℝ} {E : Submodule ℂ (Fin n → ℂ)}
    {J : Finset (Fin n)}

private structure Code (E : Submodule ℂ (Fin n → ℂ)) (J : Finset (Fin n))
    (X : ℝ) (A K d : ℕ) where
  val : Fin (K ^ d) → E
  sep : Pairwise fun i j => 1/2 ≤ dist (val i) (val j)
  bd : ∀ i, ‖val i‖ ≤ d * (K : ℝ) * X ^ A
  small : ∀ i j, j ∈ J → ‖(val i).val j‖ ≤ d * (K : ℝ) * (2 / X)

private lemma digit_gap (i j : Fin K) (ne : i ≠ j) :
    1 ≤ ‖(i.val : ℂ) - j.val‖ := by
  rw [← Int.cast_natCast, ← Int.cast_natCast (R := ℂ) j.val, ← Int.cast_sub,
    Complex.norm_intCast, le_abs]
  have h : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne h with lt | gt
  · right
    exact_mod_cast (show 1 ≤ -((i.val : ℤ) - j.val) by omega)
  · left
    exact_mod_cast (show (1 : ℤ) ≤ (i.val : ℤ) - j.val by omega)

private lemma Code.extend (B : Code E J X A K d) (pos : 0 < X)
    (room : 8 * d * (K : ℝ) ≤ X) (f : E) (global : ‖f‖ ≤ X ^ A)
    (hit : ∃ l ∈ J, ‖f.val l‖ = 1) (J' : Finset (Fin n))
    (inside : J' ⊆ J) (tiny : ∀ j ∈ J', ‖f.val j‖ ≤ 2 / X) :
    Nonempty (Code E J' X A K (d+1)) := by
  let e : Fin (K ^ (d+1)) ≃ Fin (K ^ d) × Fin K :=
    (finCongr (pow_succ K d)).trans finProdFinEquiv.symm
  let g (i : Fin (K ^ d) × Fin K) := B.val i.1 + (i.2.val : ℂ) • f
  refine ⟨⟨fun i => g (e i), ?_, ?_, ?_⟩⟩
  · intro i j ne
    by_cases eq : (e i).2 = (e j).2
    · have diff : (e i).1 ≠ (e j).1 := fun h => ne (e.injective (Prod.ext h eq))
      simpa only [g, eq, dist_add_right] using B.sep diff
    obtain ⟨l, hl, one⟩ := hit
    have old (i) : ‖(B.val i).val l‖ ≤ 1/4 := by
      apply (B.small i l hl).trans
      rw [← mul_div_assoc, div_le_iff₀ pos]
      linarith
    have change :
        1 ≤ ‖(g (e i)).val l - (g (e j)).val l‖ +
          ‖(B.val (e i).1).val l - (B.val (e j).1).val l‖ := by
      refine le_trans ?_ (norm_sub_le _ _)
      simp only [g, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [show ∀ a b c d : ℂ, a + b * f.val l - (c + d * f.val l) - (a-c) =
        (b-d) * f.val l from fun _ _ _ _ => by ring, norm_mul, one, mul_one]
      exact digit_gap _ _ eq
    have here : ‖(g (e i)).val l - (g (e j)).val l‖ ≤ dist (g (e i)) (g (e j)) := by
      rw [dist_eq_norm]
      exact norm_le_pi_norm (g (e i) - g (e j)).val l
    linarith [old (e i).1, old (e j).1,
      norm_sub_le ((B.val (e i).1).val l) ((B.val (e j).1).val l)]
  · intro i
    have first := B.bd (e i).1
    have second : ‖((e i).2.val : ℂ) • f‖ ≤ K * X ^ A := by
      rw [norm_smul, Complex.norm_natCast]
      gcongr
      exact (e i).2.isLt.le
    exact (norm_add_le _ _).trans (by push_cast; linarith)
  · intro i j hj
    have first := B.small (e i).1 j (inside hj)
    simp only [g, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have second : ‖((e i).2.val : ℂ) * f.val j‖ ≤ K * (2 / X) := by
      rw [norm_mul, Complex.norm_natCast]
      gcongr
      · exact (e i).2.isLt.le
      · exact tiny j hj
    exact (norm_add_le _ _).trans (by push_cast; linarith)

private lemma no_code {D : ℕ} (dim : finrank ℂ E ≤ 5)
    (defD : D = 20 * (A+3)) (big : 5 ≤ X)
    (room : 8 * D * (K : ℝ) ≤ X) (many : X ≤ (K : ℝ)^2)
    (B : Code E J X A K D) : False := by
  have pos : 0 < X := by linarith
  have bd (i) : ‖B.val i‖ ≤ X ^ (A+1) :=
    (B.bd i).trans (by
      rw [pow_succ, mul_comm (X ^ A)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith)
  have limit := packing dim B.val (r := 1/4) (by norm_num) (by positivity) bd
    (fun _ _ h => (show (1:ℝ)/4 + 1/4 ≤ 1/2 by norm_num).trans (B.sep h))
  rw [Fintype.card_fin, Nat.cast_pow] at limit
  have base : (1/4 + X ^ (A+1)) / (1/4) ≤ X ^ (A+2) := by
    rw [pow_succ _ (A+1)]
    nlinarith [one_le_pow₀ (show 1 ≤ X by linarith) (n := A+1)]
  have lower : X ^ (10 * (A+3)) ≤ (K : ℝ) ^ D := by
    rw [defD, show 20 * (A+3) = 2 * (10 * (A+3)) by omega, pow_mul (K:ℝ)]
    gcongr
  have upper := limit.trans (pow_le_pow_left₀ (by positivity) base 10)
  rw [← pow_mul] at upper
  exact (not_le_of_gt (pow_lt_pow_right₀ (show 1 < X by linarith)
    (show (A+2) * 10 < 10 * (A+3) by omega))) (lower.trans upper)

/-- A constant fraction of the labels on which no admissible normalized row
is small too often. The exponent in the retained fraction depends only on A. -/
theorem restrict (A : ℕ) (E : Submodule ℂ (Fin n → ℂ)) (dim : finrank ℂ E ≤ 5)
    {β : ℝ} (hb : 0 < β) (bu : β ≤ 1)
    (big : (16 * (20 * ((A:ℝ)+3))) ^ 2 ≤ X) :
    ∃ J : Finset (Fin n), β ^ (20*(A+3)) * n ≤ J.card ∧
      ∀ f : E, (∃ l ∈ J, ‖f.val l‖ = 1) → ‖f‖ ≤ X ^ A →
        ((J.filter fun i => ‖f.val i‖ ≤ 2 / X).card : ℝ) ≤ β * J.card := by
  let D := 20 * (A+3)
  have large : (16 * (D:ℝ)) ^ 2 ≤ X := by simpa [D] using big
  have pd : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by unfold D; omega)
  have five : 5 ≤ X := by nlinarith [sq_nonneg ((D:ℝ)-1)]
  have pos : 0 < X := by linarith
  let K := ⌊X / (8 * (D:ℝ))⌋₊
  have room : 8 * D * (K : ℝ) ≤ X := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have many : X ≤ (K : ℝ) ^ 2 := by
    have h := (div_lt_iff₀ (show 0 < 8 * (D:ℝ) by positivity)).mp
      (Nat.lt_floor_add_one (X / (8 * (D:ℝ))))
    have h' : X ≤ 16 * D * (K:ℝ) := by nlinarith
    have sq := pow_le_pow_left₀ pos.le h' 2
    rw [mul_pow] at sq
    apply le_of_mul_le_mul_left _ pos
    rw [← pow_two]
    exact sq.trans (mul_le_mul_of_nonneg_right large (by positivity))
  by_contra! bad
  have more (d : ℕ) (hd : d ≤ D) :
      ∃ J : Finset (Fin n), β ^ d * n ≤ J.card ∧ Nonempty (Code E J X A K d) := by
    induction d with
    | zero =>
      refine ⟨univ, by simp, ⟨⟨fun _ => 0, ?_, by simp, by simp⟩⟩⟩
      intro i j ne
      apply (ne _).elim
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      simp only [pow_zero] at hi hj
      omega
    | succ d ih =>
      obtain ⟨J, size, ⟨B⟩⟩ := ih (by omega)
      obtain ⟨f, hit, bound, grow⟩ := bad J
        ((mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hb.le bu (show d ≤ D by omega))
          (Nat.cast_nonneg n)).trans size)
      refine ⟨_, ?_, B.extend pos ?_ f bound hit _ (filter_subset _ _)
        (fun _ h => (mem_filter.mp h).2)⟩
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left size hb.le).trans grow.le
      · apply le_trans _ room
        gcongr
        omega
  obtain ⟨_, _, ⟨B⟩⟩ := more D le_rfl
  exact no_code dim rfl five room many B

end

end Max.Hypotheses.PolyMax.Annulus.Survival.Frame
