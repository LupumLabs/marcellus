import Max.Arithmetic.DyadicPencilWeighted

/-!. The original grid has at most 3n integer tie depths from depth
three on. Compare adjacent weights via a polynomial grid of lower degree.
This keeps the tie predicate on the original, multiplicative rectangle. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation

open Module Submodule Matrix Polynomial DyadicBlock DyadicExchange
open DyadicExceptionalDepths (Active Tie coefficients)

set_option autoImplicit false

noncomputable section

variable {n V : ℕ} {h d : ℤ}

/-- Linearize the exponent z of (1+H) in the auxiliary grid only. -/
private def additive (n : ℕ) (h : ℤ) (p : Box n) : PolySpace n := fun i =>
  C ((p.1.val : ℤ) ^ i.1.val) *
    (C ((9 : ℤ) ^ p.1.val) * (1 + C h * X * C (p.2.val : ℤ))) ^ i.2.val

private def auxMinor (n : ℕ) (h : ℤ) (f : Index n → Box n) :=
  (Matrix.of fun i => additive n h (f i)).det

private theorem aux_weighted :
    (∀ f, C d ∣ auxMinor n h f) ↔ ∀ f j, d ∣ (auxMinor n 1 f).coeff j * h ^ j := by
  have he (f : Index n → Box n) : auxMinor n h f = (auxMinor n 1 f).comp (C h * X) := by
    rw [← coe_compRingHom_apply, auxMinor, auxMinor, RingHom.map_det]
    congr 1
    ext i j : 1
    simp [RingHom.mapMatrix_apply, additive]
  simp only [he, C_dvd_iff_dvd_coeff, comp_C_mul_X_coeff]

private theorem aux_degree (f : Index n → Box n) : (auxMinor n 1 f).natDegree ≤ 3 * n := by
  rw [auxMinor, det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i : Index n, i.2.val := by
      apply Finset.sum_le_sum
      intro i _
      simp only [of_apply, additive, map_one, one_mul]
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_pow_le.trans
      have he : (1 + X * C ((f (σ i)).2.val : ℤ) : ℤ[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp)
          ((natDegree_mul_C_le _ _).trans (by simp)))
      exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans he)).trans (by simp)
    _ = 3 * n := by simp [Index, Fintype.sum_prod_type, Fin.sum_univ_succ, mul_comm]

private theorem aux_zero (x : Fin (n*3)) :
    additive n h (x,0) = grid n h (x,0) := by
  funext i
  simp [grid, scaledPoint, additive]

private theorem aux_one (x : Fin (n*3)) :
    additive n h (x,1) = grid n h (x,1) := by
  funext i
  simp [grid, scaledPoint, additive]

private theorem aux_mem (hh : (2 : ℤ) ∣ h) (p : Box n) : additive n h p ∈ family n h := by
  rcases p with ⟨x,u⟩
  let g := fun z => scaledPoint n h (x.val,z)
  let v := generator n h 2 x.val
  have hv : embed (v + v).val ∈ family n h :=
    subset_span (.inl ⟨_, by rw [map_add, double_zero], rfl⟩)
  have he : additive n h (x,2) = g 1 + g 1 - g 0 + (X : ℤ[X])^2 • embed (v + v).val := by
    funext ⟨i,j⟩
    have ht : (9 ^ j.val : ℤ) ^ x.val = (9 ^ x.val : ℤ) ^ j.val := pow_right_comm _ _ _
    simp only [g, v, additive, scaledPoint, embed, generator, column, Submodule.coe_add,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, ht]
    fin_cases j <;> simp (config := {decide := true}) [weight] <;> ring
  have h0 := scaled_mem n hh x.val 0
  have h1 := scaled_mem n hh x.val 1
  have h2 : additive n h (x,2) ∈ family n h := by
    rw [he]
    exact (family n h).add_mem ((family n h).sub_mem ((family n h).add_mem h1 h1) h0)
      ((family n h).smul_mem _ hv)
  fin_cases u
  · change additive n h (x,0) ∈ _
    rw [aux_zero]; exact h0
  · change additive n h (x,1) ∈ _
    rw [aux_one]; exact h1
  · exact h2

/-- For even h the raw last column is an integral polynomial combination
of the three additive columns. No coefficient is divided by two. -/
private theorem raw_mem (hh : (2 : ℤ) ∣ h) (p : Box n) :
    grid n h p ∈ span ℤ[X] (Set.range (additive n h)) := by
  obtain ⟨a,rfl⟩ := hh
  rcases p with ⟨x,u⟩
  let N := span ℤ[X] (Set.range (additive n (2*a)))
  let g := fun z => additive n (2*a) (x,z)
  have hg (z : Fin 3) : g z ∈ N := subset_span (Set.mem_range_self _)
  have he : grid n (2*a) (x,2) = g 0 + (2 + C (2*a)*X) • (g 1 - g 0) +
      ((1 + C a*X)*(1 + C (2*a)*X)) • (g 2 - (g 1 + g 1) + g 0) := by
    funext ⟨i,j⟩
    fin_cases j <;> simp [grid, scaledPoint, g, additive] <;> ring
  have h2 : grid n (2*a) (x,2) ∈ N := by
    rw [he]
    exact N.add_mem (N.add_mem (hg _) (N.smul_mem _ (N.sub_mem (hg _) (hg _))))
      (N.smul_mem _ (N.add_mem (N.sub_mem (hg _) (N.add_mem (hg _) (hg _))) (hg _)))
  fin_cases u
  · change grid n (2*a) (x,0) ∈ N
    rw [← aux_zero]; exact hg 0
  · change grid n (2*a) (x,1) ∈ N
    rw [← aux_one]; exact hg 1
  · exact h2

/-- Moving down by one level costs at most 3n bits of guaranteed content.
At the upper level use the binary rank calculation, at the lower one
use the exact integral inclusion of polynomial spans. -/
private theorem previous (hn : 1 ≤ n) (hv : 2 ≤ V) :
    Content n (2 ^ V) (2 ^ (ambientDepth n (V+1) + cost n (2 ^ (V+1)) - 3*n)) := by
  let m := ambientDepth n (V+1) + cost n (2 ^ (V+1))
  have hd : (2 : ℤ)^m ∣ 2 ^ cost n (2 ^ (V+1)) * (ambientIndex n (2 ^ (V+1)) : ℤ) :=
    (depth_iff_index hn (show 3 ≤ V+1 by omega) _).mpr le_rfl
  have hh : (2 : ℤ) ∣ 2 ^ V := dvd_pow_self _ (by omega)
  have hu : ∀ f, C ((2 : ℤ)^m) ∣ auxMinor n (2 ^ (V+1)) f := by
    intro f
    exact (_root_.map_dvd C hd).trans (family_minor _ fun i =>
      aux_mem (dvd_pow_self _ (Nat.succ_ne_zero V)) (f i))
  have hl : ∀ f, C ((2 : ℤ)^(m-3*n)) ∣ auxMinor n (2 ^ V) f := by
    rw [aux_weighted] at hu ⊢
    intro f j
    by_cases hj : j ≤ 3*n
    · have he := hu f j
      rw [pow_succ (2 : ℤ) V, mul_pow, ← mul_assoc] at he
      by_cases hm : m ≤ 3*n
      · rw [Nat.sub_eq_zero_of_le hm, pow_zero]; exact one_dvd _
      apply (mul_dvd_mul_iff_right (pow_ne_zero j (by decide : (2 : ℤ) ≠ 0))).mp
      rw [← pow_add]
      exact (pow_dvd_pow _ (by omega : m - 3*n + j ≤ m)).trans he
    rw [coeff_eq_zero_of_natDegree_lt ((aux_degree f).trans_lt (by omega)), zero_mul]
    exact dvd_zero _
  intro f
  apply det_span _ (fun _ => Set.range (additive n (2^V))) _ _
    (fun i => raw_mem hh (f i))
  intro A ha
  choose g hg using ha
  rw [show A = Matrix.of (fun i => additive n (2^V) (g i)) from
    Matrix.ext fun i j => (congrFun (hg i) j).symm]
  exact hl g

/-- High degrees are allowed in the determinant polynomials but cannot
be active at any depth in the range. -/
theorem active_le (hn : 1 ≤ n) (hv : 3 ≤ V) {j : Fin (6*n+1)}
    (hj : Active (coefficients (minor n 1) (6*n)) V j) : j.val ≤ 3*n := by
  obtain ⟨V,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : V ≠ 0)
  obtain ⟨hf,f,he⟩ := hj
  let a := (minor n 1 f).coeff j.val
  change weightedDepth n (V+1) = depth a + ↑(j.val * (V+1)) at he
  have hfin : depth a ≠ ⊤ := by
    intro h
    exact hf (he.trans (by rw [h, top_add]))
  obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [envelope_eq hn hv, ← cost_eq, ← hr, ← ENat.coe_add, ENat.coe_inj] at he
  have hd := weighted_iff.mp (previous hn (by omega : 2 ≤ V)) f j.val
  change (2 : ℤ)^_ ∣ a * (2^V)^j.val at hd
  have hp : depth ((2 : ℤ)^(V*j.val)) = ↑(V*j.val) :=
    (depth_iff _ _).mpr ⟨1, odd_one, (mul_one _).symm⟩
  rw [← pow_mul, pow_dvd_iff_le_emultiplicity, ← depth_eq, depth_mul, ← hr, hp,
    ← ENat.coe_add, ENat.coe_le_coe] at hd
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm j.val V] at he
  simp only [Nat.succ_eq_add_one] at he hd
  omega

/-- One rectangular selection works for all units at a non-tied depth. -/
theorem simultaneous (hn : 1 ≤ n) (hv : 3 ≤ V)
    (hout : ¬Tie (coefficients (minor n 1) (6*n)) V) :
    ∃ f : Index n → Box n, ∀ U : ℤ, depth (U-1) = V →
      depth (Matrix.of fun i j => ((f j).1.val : ℤ) ^ i.1.val *
        unit 9 U (f j).1.val (f j).2.val ^ i.2.val).det = weightedDepth n V := by
  have hf : weightedDepth n V ≠ ⊤ := by rw [envelope_eq hn hv]; exact ENat.coe_ne_top _
  have huniq : ∀ j k, Active (coefficients (minor n 1) (6*n)) V j →
      Active (coefficients (minor n 1) (6*n)) V k → j = k := by
    intro j k hj hk
    rcases lt_trichotomy j k with lt | eq | gt
    · exact (hout ⟨j,k,lt,hj,hk⟩).elim
    · exact eq
    · exact (hout ⟨k,j,gt,hk,hj⟩).elim
  obtain ⟨f,hf⟩ := DyadicExceptionalDepths.witness hf huniq
  refine ⟨f, fun U hu => ?_⟩
  obtain ⟨a,ha,he⟩ := (depth_iff _ _).mp hu
  have ht := hf a ha
  rw [DyadicExceptionalDepths.value_eq_eval (minor n 1) degree_le, minor, ← coe_evalRingHom,
    RingHom.map_det] at ht
  rw [← det_transpose]
  have eq : (evalRingHom (2^V*a)).mapMatrix (Matrix.of fun i => grid n 1 (f i)) =
      (Matrix.of fun i j => ((f j).1.val : ℤ) ^ i.1.val *
        unit 9 U (f j).1.val (f j).2.val ^ i.2.val)ᵀ := by
    ext i j
    simp [RingHom.mapMatrix_apply, grid, scaledPoint, unit, show 1 + 2^V*a = U by omega]
  rwa [eq] at ht

/-- At most 3n distinct integer tie depths are needed on V ≥ 3 for the
original weighted polynomial family. Away from those depths the envelope
gives the exact threshold in every dyadic unit class. -/
theorem exceptional_budget (hn : 1 ≤ n) :
    ∃ S : Finset ℕ, S.card ≤ 3*n ∧
      (∀ V, V ∈ S ↔ 3 ≤ V ∧ Tie (coefficients (minor n 1) (6*n)) V) ∧
      ∀ V, 3 ≤ V → V ∉ S → ∀ U : ℤ, depth (U-1) = V → ∀ k : ℕ,
        Bound n (unit 9 U) k ↔ (k : ℕ∞) ≤ weightedDepth n V := by
  classical
  let T := {V // 3 ≤ V ∧ Tie (coefficients (minor n 1) (6*n)) V}
  choose j k h using fun v : T => v.property.2
  let f : T → Fin (3*n) := fun v => ⟨(j v).val, lt_of_lt_of_le (h v).1
    (active_le hn v.property.1 (h v).2.2)⟩
  have desc : StrictAnti f := by
    intro v w lt
    exact (h w).1.trans_le ((h v).2.1.descend (h w).2.2 lt)
  letI : Fintype T := Fintype.ofInjective f desc.injective
  let S := (Finset.univ : Finset T).image Subtype.val
  have hm (V : ℕ) : V ∈ S ↔ 3 ≤ V ∧ Tie (coefficients (minor n 1) (6*n)) V := by
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
      exact v.property
    · exact fun h => Finset.mem_image.mpr ⟨⟨V,h⟩, Finset.mem_univ _, rfl⟩
  refine ⟨S, ?_, hm, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    simpa using Fintype.card_le_of_injective f desc.injective
  intro V hv out U hu k
  constructor
  · intro hb
    obtain ⟨g,hg⟩ := simultaneous hn hv (fun ht => out ((hm V).mpr ⟨hv,ht⟩))
    rw [← hg U hu, depth_eq, ← pow_dvd_iff_le_emultiplicity]
    exact hb (fun i => (g i).1.val) (fun i => (g i).2.val)
  · rw [actual_threshold hn hv hu, envelope_eq hn hv, ENat.coe_le_coe]
    omega

end
end Max.Arithmetic.DyadicPencil.Evaluation
