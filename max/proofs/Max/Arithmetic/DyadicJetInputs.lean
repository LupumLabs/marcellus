import Max.Arithmetic.DyadicJetCoordinates
import Max.Arithmetic.DyadicJetChannels

/-!. The interpolation condition in the two integral input channels. -/

namespace Max.Arithmetic.DyadicJetInputs

open DyadicJetCoordinates DyadicJetSeries DyadicJetSymmetry DyadicJetBinomial
open DyadicJetChannels DyadicJetWeighted DyadicJetIntegral DyadicJetElimination Matrix
open PowerSeries (coeff)

set_option autoImplicit false

noncomputable section

private lemma center_mem (c : R) (hc : (c : ℚ) = 64/9) : (64/9 : ℚ) ∈ localRing :=
  hc ▸ c.property

private def node (n : ℕ) (p : Polynomial R) := Polynomial.aeval (q (center ℚ n)) p

private lemma first_add {n : ℕ} (x y : Outer (center ℚ n)) :
    first (x+y) = first x + first y := by
  simp only [first, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  ring

private lemma first_smul {n : ℕ} (a : R) (x : Outer (center ℚ n)) :
    first (a • x) = a • first x := by
  rw [first, first, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_sub, mul_smul_comm]

private lemma coords_smul {n : ℕ} (a : R) (x : Jet ℚ n) :
    coords n (a • x) = (a : ℚ) • coords n x := by
  change coords n ((a : ℚ) • x) = _
  rw [map_smul]

def inputs (c : R) (hc : (c : ℚ) = 64/9) (n : ℕ) :
    Polynomial R →ₗ[R] (Fin n → R × R) where
  toFun p i :=
    (⟨coords n (first (node n p)) i, (input_mem (center_mem c hc) n p).1 i⟩,
     ⟨coords n (node n p).im i, (input_mem (center_mem c hc) n p).2 i⟩)
  map_add' p r := by
    funext i
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [node, first_add, map_add]
  map_smul' a p := by
    funext i
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [node, first_smul, coords_smul, map_smul]

theorem inputs_surjective (c : R) (hc : (c : ℚ) = 64/9) (n : ℕ) :
    Function.Surjective (inputs c hc n) := by
  intro x
  obtain ⟨p, ha, hb⟩ := input_surjective (center_mem c hc) n (fun i => (x i).1) (fun i => (x i).2)
  refine ⟨p, funext fun i => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact congrFun ha i
  · exact congrFun hb i

variable {n s : ℕ} {f : ℕ → R} {φ : PowerSeries ℚ}

private theorem apply_hankel (hf : ∀ i < n, (f i : ℚ) = 2^s * coeff i φ)
    (v : Fin n → R) (x : Jet ℚ n) (hx : ∀ j, (v j : ℚ) = coords n x j) (i : Fin n) :
    ((hankel n f *ᵥ v) i : ℚ) = 2^s * coords n (eval n φ * x) i.rev := by
  rw [← hankel_coords]
  change localRing.subtype ((hankel n f *ᵥ v) i) = _
  simp only [mulVec, dotProduct, map_sum, Finset.mul_sum, map_mul]
  simp only [Subring.subtype_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hx]
  simp only [hankel, Matrix.of_apply]
  split
  · rw [hf _ (by omega), mul_assoc]
  simp

private theorem apply_shifted (hf : ∀ i < n, (f i : ℚ) = 2^s * coeff i φ)
    (a : R) (v : Fin n → R) (x : Jet ℚ n) (hx : ∀ j, (v j : ℚ) = coords n x j) (i : Fin n) :
    ((shifted a (hankel n f) *ᵥ v) i : ℚ) =
      2^s * coords n ((algebraMap ℚ (Jet ℚ n) (a : ℚ) + z n) * eval n φ * x) i.rev := by
  rw [shifted_hankel, ← eval_C, ← eval_X, ← map_add, ← map_mul]
  apply apply_hankel _ v x hx
  intro j hj
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, Subring.coe_add, Subring.coe_mul, hf j hj]
  cases j with
  | zero => simp; ring
  | succ j => simp [hf j (by omega)]; ring

private lemma cast_two : ((2 : R) : ℚ) = 2 := map_ofNat localRing.subtype 2

private theorem pair_mem_iff (hc : (64/9 : ℚ) ∈ localRing) (s : ℕ)
    (x y : Jet ℚ n) (v : Fin n → R × R)
    (hx : ∀ i, ((v i).1 : ℚ) = 2^s * coords n x i.rev)
    (hy : ∀ i, ((v i).2 : ℚ) = 2^s * coords n y i.rev) :
    x ∈ Algebra.adjoin R {center ℚ n} ∧ y ∈ Algebra.adjoin R {center ℚ n} ↔
      ∃ w, v = (2 : R)^s • w := by
  rw [mem_iff hc, mem_iff hc]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun i => (⟨_, ha i.rev⟩, ⟨_, hb i.rev⟩), ?_⟩
    funext i
    apply Prod.ext <;> apply Subtype.ext
    · simpa [cast_two] using hx i
    · simpa [cast_two] using hy i
  · rintro ⟨w, rfl⟩
    constructor <;> intro i
    · have e : ((w i.rev).1 : ℚ) = coords n x i := by
        apply mul_left_cancel₀ (show (2 : ℚ)^s ≠ 0 by positivity)
        simpa [cast_two] using hx i.rev
      rw [← e]
      exact (w i.rev).1.property
    · have e : ((w i.rev).2 : ℚ) = coords n y i := by
        apply mul_left_cancel₀ (show (2 : ℚ)^s ≠ 0 by positivity)
        simpa [cast_two] using hy i.rev
      rw [← e]
      exact (w i.rev).2.property

private theorem even_core (hc : (64/9 : ℚ) ∈ localRing)
    (n k : ℕ) (hn : n = 2*k) (p : Polynomial R) :
    Interpolates ℚ n p ↔
      center ℚ n * eval n (F k) * first (node n p) ∈ Algebra.adjoin R {center ℚ n} ∧
      eval n (F k) * (2*first (node n p) + (center ℚ n+4)*(node n p).im) ∈
        Algebra.adjoin R {center ℚ n} := by
  subst n
  rw [← mem_iff_interpolates (signs _ k)]
  exact even_iff (center_nilpotent hc _) (center_unit ℚ _) k (eval _ (F k)) p

private theorem odd_core (hc : (64/9 : ℚ) ∈ localRing)
    (n k : ℕ) (hn : n = 2*k+1) (p : Polynomial R) :
    Interpolates ℚ n p ↔
      eval n (F k) * first (node n p) ∈ Algebra.adjoin R {center ℚ n} ∧
      (center ℚ n+4) * eval n (F k) * (node n p).im ∈ Algebra.adjoin R {center ℚ n} := by
  subst n
  rw [← mem_iff_interpolates (signs _ k)]
  exact odd_iff (center_nilpotent hc _) (center_unit ℚ _) k (eval _ (F k)) p

private lemma plus_four (c : R) (hc : (c : ℚ) = 64/9) (n : ℕ) :
    algebraMap ℚ (Jet ℚ n) ((c+4 : R) : ℚ) + z n = center ℚ n + 4 := by
  rw [Subring.coe_add, hc, show ((4 : R) : ℚ) = 4 from map_ofNat localRing.subtype 4,
    map_add, map_ofNat, z]
  ring

private lemma combine (n : ℕ) (x y u : Jet ℚ n) (i : Fin n) :
    coords n (u * (2*x + (center ℚ n+4)*y)) i =
      2 * coords n (u*x) i + coords n ((center ℚ n+4)*u*y) i := by
  rw [show u * (2*x + (center ℚ n+4)*y) = (u*x+u*x) + (center ℚ n+4)*u*y by ring]
  simp [two_mul]

private lemma other_coords (n k : ℕ) (y : Jet ℚ n) (i : Fin n) :
    coords n ((center ℚ n+4) * eval n (F k) * y) i =
      (64/9+4 : ℚ) * coords n (eval n (perturb (1/2) * f₀ k) * y) i := by
  have e := congrArg (eval n) (other k)
  rw [map_mul, map_add, eval_t, map_ofNat, map_mul, eval_C] at e
  rw [e, mul_assoc, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul]

theorem interpolates_iff (c : R) (hc : (c : ℚ) = 64/9) (n s : ℕ) (f g : ℕ → R)
    (hf : ∀ i < n+1, (f i : ℚ) = 2^s * coeff i (F ((n+1)/2)))
    (hg : ∀ i < n+1, (g i : ℚ) = 2^s * coeff i (perturb (1/2) * f₀ ((n+1)/2)))
    (p : Polynomial R) :
    Interpolates ℚ (n+1) p ↔ ∃ y, action n c f g (inputs c hc (n+1) p) = (2 : R)^s • y := by
  let v := inputs c hc (n+1) p
  let x := first (node (n+1) p)
  let y := (node (n+1) p).im
  have hx (i) : ((v i).1 : ℚ) = coords (n+1) x i := rfl
  have hy (i) : ((v i).2 : ℚ) = coords (n+1) y i := rfl
  have hm := center_mem c hc
  have ha := apply_hankel hf (fun i => (v i).1) x hx
  by_cases h : (n+1)%2 = 0
  · rw [even_core hm (n+1) ((n+1)/2) (by omega), action, if_pos h]
    apply pair_mem_iff hm
    · intro i
      have e := apply_shifted hf c (fun i => (v i).1) x hx i
      rw [hc, z, add_sub_cancel] at e
      exact e
    · intro i
      have e := apply_shifted hf (c+4) (fun i => (v i).2) y hy i
      rw [plus_four c hc] at e
      simp only [DyadicJetInterleave.action, Subring.coe_add, Subring.coe_mul, cast_two]
      rw [ha i, e, combine]
      unfold x y
      ring
  rw [odd_core hm (n+1) ((n+1)/2) (by omega), action, if_neg h]
  apply pair_mem_iff hm
  · exact ha
  · intro i
    have e := apply_hankel hg (fun i => (v i).2) y hy i
    rw [Subring.coe_mul, Subring.coe_add, hc,
      show ((4 : R) : ℚ) = 4 from map_ofNat localRing.subtype 4, e, other_coords]
    unfold y
    ring

end
end Max.Arithmetic.DyadicJetInputs
