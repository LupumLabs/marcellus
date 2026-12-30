import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Count
import Max.Hypotheses.PolyMax.Challenge.Bound

/-! # The remaining ultra-flat equilibria

One unit direction must defeat the gain test at every center, even
centers with very deep gaps. A polynomial count of these roots alone
would suffice. The other roots need no hypothesis beyond equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- The strict failure has a simultaneous unit witness. -/
def UltraFlat (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) : Prop :=
  Equilibrium p q x ∧ ∃ v : Space, ‖v‖ = 1 ∧ ∀ j,
    ‖fderiv ℝ (field p q) x v‖ < (theta p x j / 2)^L * slope p q x

theorem theta_pos_of_root (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (root : Equilibrium p q x) (j : Fin n) : 0 < theta p x j := by
  refine theta_pos_iff.mpr ⟨root.1 j,?_⟩
  by_contra! all
  have hz := root.2
  rw [field,Finset.sum_eq_single j] at hz
  · exact (smul_ne_zero (div_ne_zero (hq j) (pow_ne_zero 3 (dist_pos.mpr (root.1 j)).ne'))
      (sub_ne_zero.mpr (root.1 j))) hz
  · exact fun i _ ne => (ne (hp (all i).symm)).elim
  · simp

theorem ultraFlat_iff (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    UltraFlat p q L x ↔ Equilibrium p q x ∧ ¬Adaptive p q L x := by
  constructor
  · rintro ⟨root,v,hv,loss⟩
    refine ⟨root,?_⟩
    rintro ⟨_,j,_,gain⟩
    exact (loss j).not_ge (by simpa only [hv,mul_one] using gain v)
  rintro ⟨root,bad⟩
  obtain ⟨j,_,minimal⟩ := Finset.exists_min_image Finset.univ (theta p x)
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have pos := theta_pos_of_root hp hq root j
  have loss : ∃ v : Space, ‖fderiv ℝ (field p q) x v‖ <
      (theta p x j / 2)^L * (slope p q x * ‖v‖) := by
    by_contra! gain
    exact bad ⟨root,j,pos,gain⟩
  obtain ⟨v,hv⟩ := loss
  have nz : v ≠ 0 := by rintro rfl; simp at hv
  have nv := norm_pos_iff.mpr nz
  have hs := slope_pos ⟨_, hq j⟩ root.1
  refine ⟨root,‖v‖⁻¹ • v,?_,fun i => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ nv.ne']
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_lt_iff₀ nv]
  have a := pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (minimal i (Finset.mem_univ _)) (by norm_num : (0:ℝ) ≤ 2)) L
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ slope p q x * ‖v‖ by positivity)
  exact hv.trans_le (by linarith only [b])

/-- An arbitrary budget for the residual count suffices at the cost of
one explicit adaptive bound. Regularity here is a global hypothesis. -/
def ResidualBound (precision B : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → (∀ i, q i ≠ 0) →
    (∀ x, Equilibrium p q x → Nondegenerate p q x) →
    {x | UltraFlat p q (precision n) x}.encard ≤ B n

theorem ResidualBound.transfer {precision B : ℕ → ℕ} (h : ResidualBound precision B) :
    Challenge.Bound (fun n => B n + Adaptive.constant * n * (precision n+1)^3) := by
  intro n hn q p hp hq reg
  have regular (x : Space) (hit : Equilibrium p q x) : Nondegenerate p q x := by
    have mem := Challenge.mem_iff.mpr hit
    exact Challenge.mem_nondegenerate_iff.mp ⟨mem,reg x mem⟩
  have sub : Challenge.equilibria q p ⊆ {x | UltraFlat p q (precision n) x} ∪
      {x | Adaptive p q (precision n) x} := by
    intro x hx
    by_cases yes : Adaptive p q (precision n) x
    · exact Or.inr yes
    exact Or.inl ((ultraFlat_iff hn hp hq).mpr ⟨Challenge.mem_iff.mp hx,yes⟩)
  refine (encard_mono sub).trans ((encard_union_le _ _).trans ?_)
  rw [Nat.cast_add]
  exact add_le_add (h n hn q p hp hq regular) (Adaptive.encard ⟨_,hq ⟨0,hn⟩⟩ p _)

/-- For any prescribed polynomial precision scale, only the ultra-flat
part of the globally regular locus remains to be counted. -/
theorem polynomial_iff_residual (A e : ℕ) :
    PolynomialMaxwell ↔ ∃ C d : ℕ, ResidualBound (fun n => A*n^e) (fun n => C*n^d) := by
  rw [← Challenge.polynomial_iff]
  constructor
  · rintro ⟨C,d,h⟩
    refine ⟨C,d,fun n hn q p hp hq reg => ?_⟩
    refine (encard_mono (show {x | UltraFlat p q (A*n^e) x} ⊆ Challenge.equilibria q p from
      fun _ hx => Challenge.mem_iff.mpr hx.1)).trans (h n hn q p hp hq ?_)
    exact fun x hx => (Challenge.mem_nondegenerate_iff.mpr (reg x (Challenge.mem_iff.mp hx))).2
  rintro ⟨C,d,h⟩
  refine ⟨C+Adaptive.constant*(A+1)^3,max d (1+3*e),?_⟩
  intro n hn q p hp hq reg
  refine (h.transfer n hn q p hp hq reg).trans (ENat.coe_le_coe.mpr ?_)
  have le : A*n^e + 1 ≤ (A+1)*n^e := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hn) _
  dsimp only
  rw [add_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hn (le_max_left _ _))) ?_
  calc
    _ ≤ Adaptive.constant * n * ((A+1)*n^e)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = Adaptive.constant * (A+1)^3 * n^(1+3*e) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))

end
end Max.Hypotheses.PolyMax.Conditioned
