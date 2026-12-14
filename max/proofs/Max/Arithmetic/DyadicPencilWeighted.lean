import Max.Arithmetic.DyadicPencilEnvelope
import Max.Arithmetic.DyadicExceptionalDepths

/-!. Weighted content on the finite evaluation rectangle. The upper
bounds use evaluation at one and extraction of the first nontrivial
coefficient after column differences. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation

open Module Submodule Matrix Polynomial DyadicBlock DyadicEvaluation DyadicExchange
  InterpolationJetRank

set_option autoImplicit false

noncomputable section

variable {n V k : ℕ} {h d : ℤ}

abbrev Box (n : ℕ) := Fin (n * 3) × Fin 3

def grid (n : ℕ) (h : ℤ) (p : Box n) : PolySpace n := scaledPoint n h (p.1.val,p.2.val)

/-- A polynomial minor of the original 9n-column rectangle with H = hX.
Each evaluated column is written as a row, which preserves the determinant. -/
def minor (n : ℕ) (h : ℤ) (f : Index n → Box n) : ℤ[X] :=
  (Matrix.of fun i => grid n h (f i)).det

def Content (n : ℕ) (h d : ℤ) : Prop := ∀ f, C d ∣ minor n h f

/-- Dilation by h multiplies coefficient j by the exact weight h^j. -/
theorem weighted_iff :
    Content n h d ↔ ∀ f j, d ∣ (minor n 1 f).coeff j * h ^ j := by
  have he (f : Index n → Box n) : minor n h f = (minor n 1 f).comp (C h * X) := by
    rw [← coe_compRingHom_apply, minor, minor, RingHom.map_det]
    congr 1
    ext i j : 1
    simp [RingHom.mapMatrix_apply, grid, scaledPoint]
  simp only [Content, he, C_dvd_iff_dvd_coeff, comp_C_mul_X_coeff]

theorem lower (hh : (2 : ℤ) ∣ h)
    (hd : d ∣ 2 ^ cost n h * (ambientIndex n h : ℤ)) : Content n h d := by
  intro f
  exact (_root_.map_dvd C hd).trans (family_minor _ fun i =>
    scaled_mem n hh (f i).1.val (f i).2.val)

private def rows (hn : 1 ≤ n) (i : Index n) : Row n 3 :=
  ⟨⟨0,hn⟩, ⟨i.1.val, by simp⟩, i.2⟩

private theorem span_grid (hn : 1 ≤ n) (U : ℤ) (w : Space n)
    (S : Submodule ℤ (Space n))
    (hf : ∀ (x : Fin (n*3)) (z : Fin 3), (fun i : Index n =>
      w i * ((x.val : ℤ) ^ i.1.val * (9 ^ x.val * U ^ z.val) ^ i.2.val)) ∈ S)
    (x z : ℕ) :
    (fun i : Index n => w i * ((x : ℤ) ^ i.1.val * (9 ^ x * U ^ z) ^ i.2.val)) ∈ S := by
  let D : End ℤ (Space n) :=
    { toFun := fun v i => w i * v i
      map_add' := fun v u => by ext; simp [mul_add]
      map_smul' := fun c v => by ext; simp [mul_left_comm] }
  have he := mem_of_box 9 U (rows hn) (S.comap D) (by
    intro x y z
    rw [mem_comap]
    simpa only [D, LinearMap.coe_mk, AddHom.coe_mk, rows, entry, pow_zero, mul_one] using hf x z)
    x 0 z
  rw [mem_comap] at he
  simpa only [D, LinearMap.coe_mk, AddHom.coe_mk, rows, entry, pow_zero, mul_one] using he

/-- Specializing at one bounds the original determinant grid. -/
theorem at_one (hn : 1 ≤ n) (hd : Content n h ((2 : ℤ)^k)) :
    Bound n (unit 9 (1+h)) k := by
  let f := fun p : Box n => fun i : Index n =>
    (p.1.val : ℤ) ^ i.1.val * (9 ^ p.1.val * (1+h) ^ p.2.val) ^ i.2.val
  have hm (p : Index n → Box n) : (2 : ℤ)^k ∣ (Matrix.of fun i => f (p i)).det := by
    have he := _root_.map_dvd (evalRingHom 1) (hd p)
    rw [minor, RingHom.map_det] at he
    have heq : (evalRingHom 1).mapMatrix (Matrix.of fun i => grid n h (p i)) =
        Matrix.of (fun i => f (p i)) := by
      ext i j
      simp [RingHom.mapMatrix_apply, f, grid, scaledPoint]
    rw [heq] at he
    simpa using he
  intro x z
  rw [← det_transpose]
  refine (index_iff _ _).mp ((minors_iff _ _).mp hm) _ (fun i => ?_)
  have he := span_grid hn (1+h) (fun _ => 1) (span ℤ (Set.range f)) (by
    intro a b
    simp only [one_mul]
    exact subset_span ⟨(a,b), rfl⟩) (x i) (z i)
  simpa only [one_mul] using! he

/-- After extracting X and X² from the two difference groups the leading
columns are the simplified list. -/
private def leading (n : ℕ) (a : ℤ) (p : Box n) : PolySpace n :=
  let x := p.1.val
  if p.2 = 0 then embed (column n (2*a) 0 x)
  else if p.2 = 1 then pair (generator n (2*a) 1 x) (generator n (2*a) 2 x)
  else ((1 + C a * X) * (1 + C (2*a) * X)) •
    embed (column n (2*a) 2 x + column n (2*a) 2 x)

private theorem leading_zero (a : ℤ) (p : Box n) (i : Index n) :
    (leading n a p i).eval 0 = listColumn n (2*a) false (p.2,p.1.val) i := by
  rcases p with ⟨x,u⟩
  fin_cases u <;> simp (config := {decide := true}) [leading, listColumn, middle, pair, embed,
    generator]

private theorem leading_mem (a : ℤ) (p : Box n) : (X : ℤ[X]) ^ 2 • leading n a p ∈
    span ℤ[X] (Set.range (grid n (2*a))) := by
  let P := span ℤ[X] (Set.range (grid n (2*a)))
  rcases p with ⟨x,u⟩
  let g := fun u => grid n (2*a) (x,u)
  have hg (u : Fin 3) : g u ∈ P := subset_span (Set.mem_range_self _)
  let y := C (2*a) * X
  let r : PolySpace n :=
    if u = 0 then (X : ℤ[X])^2 • g 0 else if u = 1 then (X : ℤ[X]) • (g 1 - g 0)
    else g 2 - (2 + y) • g 1 + (1 + y) • g 0
  have hr : r ∈ P := by
    unfold r
    split
    · exact P.smul_mem _ (hg _)
    split
    · exact P.smul_mem _ (P.sub_mem (hg _) (hg _))
    · exact P.add_mem (P.sub_mem (hg _) (P.smul_mem _ (hg _))) (P.smul_mem _ (hg _))
  suffices (X : ℤ[X]) ^ 2 • leading n a (x,u) = r by rw [this]; exact hr
  funext ⟨i,j⟩
  have he : (9 ^ j.val : ℤ) ^ x.val = (9 ^ x.val : ℤ) ^ j.val := pow_right_comm _ _ _
  fin_cases u <;> simp (config := {decide := true}) only [leading, r, g, y, grid, scaledPoint,
    pair, embed, column, generator, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    he, if_true, if_false] <;> fin_cases j <;>
    simp (config := {decide := true}) [weight] <;> ring

private theorem leading_dvd (a : ℤ) (hd : Content n (2*a) d) (p : Index n → Box n) :
    d ∣ (Matrix.of fun i => listColumn n (2*a) false ((p i).2, (p i).1.val)).det := by
  let M := Matrix.of fun i => leading n a (p i)
  have he : C d ∣ ((X : ℤ[X])^2 • M).det := by
    apply det_span _ (fun _ => Set.range (grid n (2*a))) _ _ (fun i => leading_mem a (p i))
    intro A ha
    choose f hf using ha
    rw [show A = Matrix.of (fun i => grid n (2*a) (f i)) from
      Matrix.ext fun i j => (congrFun (hf i) j).symm]
    exact hd f
  rw [det_smul, ← pow_mul, C_dvd_iff_dvd_coeff] at he
  have hl := he (0 + 2 * Fintype.card (Index n))
  rw [coeff_X_pow_mul, coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det] at hl
  have heq : (evalRingHom 0).mapMatrix M =
      Matrix.of fun i => listColumn n (2*a) false ((p i).2, (p i).1.val) :=
    Matrix.ext fun i j => leading_zero a (p i) j
  rwa [heq] at hl

/-- The coefficient bound also controls the simplified list. Only even h
is needed for the extraction. -/
theorem at_zero (hn : 1 ≤ n) (hh : (2 : ℤ) ∣ h) (hd : Content n h ((2 : ℤ)^k)) :
    ListBound n h false k := by
  obtain ⟨a,rfl⟩ := hh
  let f := fun p : Box n => listColumn n (2*a) false (p.2,p.1.val)
  have hf (p : Index n → Box n) : (2 : ℤ)^k ∣ (Matrix.of fun i => f (p i)).det :=
    leading_dvd a hd p
  intro p
  rw [← det_transpose]
  refine (index_iff _ _).mp ((minors_iff _ _).mp hf) _ (fun i => ?_)
  let u := (p i).1
  let w : Space n := fun r => if u = 2 then 2 * weight (2*a) u r.2 else weight (2*a) u r.2
  have he (x z : ℕ) : (fun r : Index n =>
      w r * ((x : ℤ) ^ r.1.val * (9 ^ x * (1 : ℤ) ^ z) ^ r.2.val)) =
      listColumn n (2*a) false (u,x) := by
    funext r
    rw [one_pow, mul_one, pow_right_comm]
    change (if u = 2 then _ else _) * _ = listColumn n (2*a) false (u,x) r
    generalize u = j
    fin_cases j <;> simp (config := {decide := true}) [listColumn, middle, generator, column] <;>
      ring
  have hs := span_grid hn 1 w (span ℤ (Set.range f)) (by
    intro x z
    rw [he]
    exact subset_span ⟨(x,u), rfl⟩) (p i).2 0
  rw [he] at hs
  exact hs

theorem scale_depth (V : ℕ) : depth (1 + (2 : ℤ)^V - 1) = V := by
  rw [add_sub_cancel_left]
  exact (depth_iff _ _).mpr ⟨1, odd_one, (mul_one _).symm⟩

/-- Exact weighted content on the original finite rectangle. -/
theorem weighted_threshold (hn : 1 ≤ n) (hv : 3 ≤ V) :
    (∀ f j, (2 : ℤ)^k ∣ (minor n 1 f).coeff j * ((2 : ℤ)^V) ^ j) ↔
      k ≤ ambientDepth n V + cost n (2 ^ V) := by
  have hh : (2 : ℤ) ∣ 2 ^ V := dvd_pow_self _ (by omega)
  rw [← weighted_iff]
  constructor
  · intro hd
    have hs := (simplified_threshold hn hv).mp (at_zero hn hh hd)
    have hc := (actual_threshold hn hv (scale_depth V)).mp (at_one hn hd)
    rw [cost_eq]
    omega
  · intro he
    exact lower hh ((depth_iff_index hn hv _).mpr he)

/-- An equality of thresholds over the three original families. -/
theorem weighted_endpoints (hn : 1 ≤ n) (hv : 3 ≤ V) {U : ℤ} (hu : depth (U - 1) = V) :
    (∀ f j, (2 : ℤ)^k ∣ (minor n 1 f).coeff j * ((2 : ℤ)^V) ^ j) ↔
      ListBound n (2 ^ V) false k ∧ Bound n (unit 9 U) k := by
  rw [weighted_threshold hn hv, cost_eq, simplified_threshold hn hv, actual_threshold hn hv hu]
  omega

/-- The raw rectangle has two nonconstant branches of degrees at most two
and four per order. This bound concerns the original minors individually. -/
theorem degree_le (f : Index n → Box n) : (minor n 1 f).natDegree ≤ 6 * n := by
  rw [minor, det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i : Index n, i.2.val * 2 := by
      apply Finset.sum_le_sum
      intro i _
      simp only [of_apply, grid, scaledPoint, map_one, one_mul]
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_pow_le.trans
      apply Nat.mul_le_mul_left
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_pow_le.trans
      have he : (1 + X : ℤ[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left _ he).trans (by
        rw [Nat.mul_one]; exact Nat.le_of_lt_succ (f (σ i)).2.isLt)
    _ = 6 * n := by
      simp [Index, Fintype.sum_prod_type, Fin.sum_univ_succ, mul_comm]

/-- F in the finite coefficient-envelope API. -/
def weightedDepth (n V : ℕ) :=
  DyadicExceptionalDepths.envelope (DyadicExceptionalDepths.coefficients (minor n 1) (6*n)) V

private theorem weight_test (a : ℤ) (j : ℕ) :
    (k : ℕ∞) ≤ depth a + ↑(j*V) ↔ (2 : ℤ)^k ∣ a * ((2 : ℤ)^V)^j := by
  have he : depth ((2 : ℤ)^(j*V)) = ↑(j*V) :=
    (depth_iff _ _).mpr ⟨1, odd_one, (mul_one _).symm⟩
  rw [← pow_mul, Nat.mul_comm V, pow_dvd_iff_le_emultiplicity, ← depth_eq, depth_mul, he]

/-- The finite weighted coefficient envelope is the minimum of the two
endpoint depths. It equals the common ambient depth plus the generic corank. -/
theorem envelope_eq (hn : 1 ≤ n) (hv : 3 ≤ V) :
    weightedDepth n V =
      (↑(ambientDepth n V + min (simplified n (2 ^ V)) (coupled n (2 ^ V))) : ℕ∞) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [ENat.coe_le_coe, ← cost_eq, ← weighted_threshold hn hv]
  unfold weightedDepth DyadicExceptionalDepths.envelope
  simp only [Finset.le_inf_iff, Finset.mem_univ, forall_const, DyadicExceptionalDepths.weight,
    DyadicExceptionalDepths.coefficients, weight_test]
  constructor
  · intro h f j
    by_cases hj : j < 6*n+1
    · exact h (f, ⟨j,hj⟩)
    rw [coeff_eq_zero_of_natDegree_lt ((degree_le f).trans_lt (by omega)), zero_mul]
    exact dvd_zero _
  · exact fun h p => h _ _

/-- The generic pencil over any proper extension computes the original
weighted coefficient envelope, including at tied depths. -/
theorem envelope_generic (hn : 1 ≤ n) (hv : 3 ≤ V)
    {K : Type*} [Field K] [Algebra Binary K] (t : K) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    let h : ℤ := 2 ^ V
    weightedDepth n V = ↑(ambientDepth n V + (finrank Binary (Q n h) -
      pencilRank (delta n h) (alpha n h) (beta n h) t)) := by
  dsimp only
  rw [generic_min _ _ _ ht₀ ht₁, envelope_eq hn hv]

end
end Max.Arithmetic.DyadicPencil.Evaluation
