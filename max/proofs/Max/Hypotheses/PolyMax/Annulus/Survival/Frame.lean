import Max.Hypotheses.PolyMax.Annulus.Survival.Frame.Restriction
import Max.Hypotheses.PolyMax.Annulus.Survival.Frame.Grouping

/-! # Close groups of columns with few small evaluations

The column labels are selected once. Every linear row whose global maximum
is at most a prescribed power of X times its maximum on the retained labels
sees little variation within groups, and few small representatives.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Survival.Frame

open Finset

set_option autoImplicit false
noncomputable section

private lemma size_bounds {n m k j : ℕ} {X c : ℝ} (hk : 0 < k) (pc : 0 < c)
    (big : 2 ≤ X) (hc : 1 / c ≤ X) (hn : X^1024 ≤ n)
    (low : 2 * k * c * n ≤ (j : ℝ)) (upper : (j:ℝ) ≤ k * (m + X^110)) :
    c * n ≤ m ∧ (j:ℝ) ≤ 2 * k * m := by
  have tail : X^110 ≤ c * n := by
    have small : X^111 ≤ (n:ℝ) := (pow_le_pow_right₀ (by linarith)
      (show 111 ≤ (1024:ℕ) by decide)).trans hn
    have pos : 0 < X := by linarith
    have inv := (div_le_iff₀ pc).mp hc
    calc
      _ ≤ X ^ 110 * (X * c) := le_mul_of_one_le_right (by positivity) inv
      _ = c * X ^ 111 := by ring
      _ ≤ c * n := by gcongr
  have count : c * n ≤ m := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by positivity)
    linarith [mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg k)]
  exact ⟨count, by linarith [mul_le_mul_of_nonneg_left (tail.trans count) (Nat.cast_nonneg k)]⟩

/-- Extract a positive fraction of disjoint groups from a family of columns
in complex dimension five. The subset J and the groups are simultaneous
for all rows with the indicated bound on global growth. -/
theorem groups (A k : ℕ) (hk : 0 < k) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c X₀ : ℝ, 0 < c ∧ ∀ {n : ℕ} {X : ℝ}, 2 ≤ X → X₀ ≤ X → X^1024 ≤ (n:ℝ) →
      ∀ v : Fin n → Fin 5 → ℂ, ∃ (m : ℕ) (G : (Fin m × Fin k) ↪ Fin n) (J : Finset (Fin n)),
        c*n ≤ (m:ℝ) ∧ (∀ ij, G ij ∈ J) ∧
          ∀ (a : Fin 5 → ℂ) (N : ℝ), let f := fun i => ∑ l, a l * v i l
            0 < N → IsGreatest ((fun i => ‖f i‖) '' (J : Set (Fin n))) N →
            (∀ i, ‖f i‖ ≤ X^A * N) →
            (∀ i j l, X^10 * ‖f (G (i,j)) - f (G (i,l))‖ ≤ N) ∧
            ((univ.filter fun i => X * ‖f (G (i,⟨0,hk⟩))‖ ≤ N).card : ℝ) ≤ θ * m := by
  let β := min 1 (θ / (2 * (k:ℝ)))
  let c := β ^ (20*(A+3)) / (2 * k)
  have pb : 0 < β := by unfold β; positivity
  have pc : 0 < c := by unfold c; positivity
  let R : ℝ := (16 * (20 * ((A:ℝ)+3))) ^ 2
  refine ⟨c, max (max 5 R) (1/c), pc, ?_⟩
  intro n X big hi hn v
  obtain ⟨h₁, hc⟩ := max_le_iff.mp hi
  obtain ⟨five, hR⟩ := max_le_iff.mp h₁
  obtain ⟨J, size, few⟩ := restrict A _ (rows_rank v) pb (min_le_left _ _) hR
  let w (i : J) := v i.val
  obtain ⟨m, H, upper, close⟩ := close_groups w hk five
  let G := H.trans (Function.Embedding.subtype fun i => i ∈ J)
  rw [Fintype.card_coe] at upper
  have eq : 2 * k * c = β ^ (20*(A+3)) := by
    unfold c
    field_simp
  obtain ⟨count, retained⟩ := size_bounds hk pc big hc hn (j := J.card)
    (by rw [eq]; exact size) upper
  refine ⟨m, G, J, count, fun ij => (H ij).property, ?_⟩
  intro a N f hN maxN bound
  refine ⟨close a N hN (fun i => maxN.2 ⟨i.val, i.property, rfl⟩), ?_⟩
  let u : (rows v).range := ⟨rows v a, a, rfl⟩
  let g := (N:ℂ)⁻¹ • u
  have eval (i) : ‖g.val i‖ = N⁻¹ * ‖f i‖ := by
    change ‖(N : ℂ)⁻¹ • f i‖ = _
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hN.le]
  have hit : ∃ l ∈ J, ‖g.val l‖ = 1 := by
    obtain ⟨l, hl, e⟩ := maxN.1
    change ‖f l‖ = N at e
    exact ⟨l, hl, by rw [eval, e, inv_mul_cancel₀ hN.ne']⟩
  have bd : ‖g‖ ≤ X^A := by
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ X^A by positivity) (x := g.val)).mpr
    intro i
    rw [eval, inv_mul_le_iff₀ hN, mul_comm N]
    exact bound i
  let rep (i : Fin m) := G (i,⟨0,hk⟩)
  have inj : Function.Injective rep :=
    fun _ _ e => congrArg Prod.fst (G.injective e)
  have px : 0 < X := by linarith
  have covers :
      (univ.filter fun i => X * ‖f (rep i)‖ ≤ N).image rep ⊆
        J.filter fun i => ‖g.val i‖ ≤ 2 / X := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    refine mem_filter.mpr ⟨(H (i,⟨0,hk⟩)).property, ?_⟩
    rw [eval, inv_mul_le_iff₀ hN, ← mul_div_assoc, le_div_iff₀ px]
    linarith [(mem_filter.mp hi).2]
  have cmp := card_le_card covers
  rw [card_image_of_injective _ inj] at cmp
  have frac : β * (2 * k) ≤ θ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact (Nat.cast_le.mpr cmp).trans ((few g hit bd).trans
    ((mul_le_mul_of_nonneg_left retained pb.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right frac (by positivity))))

end

end Max.Hypotheses.PolyMax.Annulus.Survival.Frame
