import Max.Arithmetic.DyadicJetSeries

/-!. Monomial coordinates in the scalar jets, with rows reversed for multiplication. -/

namespace Max.Arithmetic.DyadicJetCoordinates

open DyadicJetSeries DyadicJetSymmetry DyadicJetWeighted Matrix
open PowerSeries (coeff)

set_option autoImplicit false

noncomputable section

private def assemble (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] Jet ℚ n where
  toFun v := ∑ i, v i • z n ^ i.val
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, smul_smul]

private lemma assemble_coeff (n : ℕ) (f : PowerSeries ℚ) :
    assemble n (fun i => coeff i.val f) = eval n f := by
  rw [eval_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [assemble, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def]

private lemma assemble_bijective (n : ℕ) : Function.Bijective (assemble n) := by
  constructor
  · intro a b h
    let lift (v : Fin n → ℚ) := PowerSeries.mk fun i => if hi : i < n then v ⟨i, hi⟩ else 0
    have e (v) : assemble n v = eval n (lift v) := by
      rw [← assemble_coeff]
      congr 1
      funext i
      simp [lift]
    rw [e, e, eval_eq_iff] at h
    funext i
    simpa [lift] using h i.val i.isLt
  · intro x
    obtain ⟨f, rfl⟩ := eval_surjective n x
    exact ⟨_, assemble_coeff n f⟩

def coords (n : ℕ) : Jet ℚ n ≃ₗ[ℚ] (Fin n → ℚ) :=
  (LinearEquiv.ofBijective (assemble n) (assemble_bijective n)).symm

theorem coords_symm (n : ℕ) (v : Fin n → ℚ) :
    (coords n).symm v = ∑ i, v i • z n ^ i.val := rfl

theorem coords_eval (n : ℕ) (f : PowerSeries ℚ) :
    coords n (eval n f) = fun i => coeff i.val f :=
  (coords n).apply_eq_iff_eq_symm_apply.mpr (assemble_coeff n f).symm

theorem mem_iff {R : Subring ℚ} (hc : (64/9 : ℚ) ∈ R) (n : ℕ) (x : Jet ℚ n) :
    x ∈ Algebra.adjoin R {center ℚ n} ↔ ∀ i, coords n x i ∈ R := by
  obtain ⟨f, rfl⟩ := eval_surjective n x
  rw [eval_mem_iff hc, coords_eval]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

theorem hankel_mul (n : ℕ) (f g : PowerSeries ℚ) (i : Fin n) :
    (hankel n (fun j => coeff j f) *ᵥ fun j : Fin n => coeff j.val g) i =
      coeff i.rev.val (f*g) := by
  let a (j : ℕ) := (if i.val+j < n then coeff (n-1-(i.val+j)) f else 0) * coeff j g
  change (∑ j : Fin n, a j.val) = _
  rw [Fin.sum_univ_eq_sum_range a, mul_comm f g, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l => coeff j g * coeff l f)]
  have e : ∑ j ∈ Finset.range i.rev.val.succ, a j = ∑ j ∈ Finset.range n, a j := by
    refine Finset.sum_subset (Finset.range_mono i.rev.isLt) ?_
    intro j _ hj
    rw [Finset.mem_range, Fin.val_rev] at hj
    unfold a
    rw [if_neg (by omega), zero_mul]
  rw [← e]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range, Fin.val_rev] at hj
  unfold a
  rw [if_pos (by omega), Fin.val_rev, show n-1-(i.val+j) = n-(i.val+1)-j by omega, mul_comm]

theorem hankel_coords (n : ℕ) (f : PowerSeries ℚ) (x : Jet ℚ n) (i : Fin n) :
    (hankel n (fun j => coeff j f) *ᵥ coords n x) i =
      coords n (eval n f * x) i.rev := by
  obtain ⟨g, rfl⟩ := eval_surjective n x
  rw [coords_eval, ← map_mul, coords_eval]
  exact hankel_mul _ _ _ _

theorem mul_mem_iff {R : Subring ℚ} (hc : (64/9 : ℚ) ∈ R) (n : ℕ)
    (f : PowerSeries ℚ) (x : Jet ℚ n) :
    eval n f * x ∈ Algebra.adjoin R {center ℚ n} ↔
      ∀ i, (hankel n (fun j => coeff j f) *ᵥ coords n x) i ∈ R := by
  simp only [mem_iff hc, hankel_coords]
  exact ⟨fun h i => h i.rev, fun h i => by simpa using h i.rev⟩

theorem center_nilpotent {R : Subring ℚ} (hc : (64/9 : ℚ) ∈ R) (n : ℕ) :
    IsNilpotent (center ℚ n - algebraMap R (Jet ℚ n) ⟨64/9, hc⟩) := by
  rw [IsScalarTower.algebraMap_eq R ℚ (Jet ℚ n)]
  exact ⟨n, center_pow ℚ n⟩

theorem input_mem {R : Subring ℚ} (hc : (64/9 : ℚ) ∈ R) (n : ℕ) (p : Polynomial R) :
    (∀ i, coords n (first (Polynomial.aeval (q (center ℚ n)) p)) i ∈ R) ∧
    (∀ i, coords n (Polynomial.aeval (q (center ℚ n)) p).im i ∈ R) := by
  obtain ⟨ha, hb⟩ := (mem_order_iff (center_nilpotent hc n)
    (Polynomial.aeval (q (center ℚ n)) p)).mp (Polynomial.aeval_mem_adjoin_singleton _ _)
  rw [← mem_iff hc, ← mem_iff hc]
  exact ⟨sub_mem ha (mul_mem (ofNat_mem _ _) hb), hb⟩

/-- Integral polynomial inputs realize the two monomial coordinate vectors independently. -/
theorem input_surjective {R : Subring ℚ} (hc : (64/9 : ℚ) ∈ R) (n : ℕ) (a b : Fin n → R) :
    ∃ p : Polynomial R,
      coords n (first (Polynomial.aeval (q (center ℚ n)) p)) = (fun i => (a i : ℚ)) ∧
      coords n (Polynomial.aeval (q (center ℚ n)) p).im = (fun i => (b i : ℚ)) := by
  let x := (coords n).symm (fun i => (a i : ℚ))
  let y := (coords n).symm (fun i => (b i : ℚ))
  have hx : x ∈ Algebra.adjoin R {center ℚ n} := by
    rw [mem_iff hc, show coords n x = _ from (coords n).apply_symm_apply _]
    exact fun i => (a i).property
  have hy : y ∈ Algebra.adjoin R {center ℚ n} := by
    rw [mem_iff hc, show coords n y = _ from (coords n).apply_symm_apply _]
    exact fun i => (b i).property
  let v : Outer (center ℚ n) := ⟨x + 2*y, y⟩
  have hv : v ∈ order R (center ℚ n) := (mem_order_iff (center_nilpotent hc n) v).mpr
    ⟨add_mem hx (mul_mem (ofNat_mem _ _) hy), hy⟩
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval R _ hv
  refine ⟨p, ?_⟩
  rw [hp, show first v = x from add_sub_cancel_right _ _]
  exact ⟨(coords n).apply_symm_apply _, (coords n).apply_symm_apply _⟩

end
end Max.Arithmetic.DyadicJetCoordinates
