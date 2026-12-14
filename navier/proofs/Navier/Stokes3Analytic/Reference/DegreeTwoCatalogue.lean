import Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow
import Navier.Stokes3Analytic.Reference.FinitePressureNormal
import Navier.Stokes3Analytic.Reference.SignedBounds
import Mathlib.Data.Prod.Lex

/-! The integer catalogue and ordered pair lookup used by `FrequencyFrame` and `DegreeTwo`.
This is a mathematical model of the native enumeration. A source adapter must still identify
the returned native arrays with these lists. -/

namespace Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue

open Supplier FinitePath

private def side (N : ℕ) : List ℤ :=
  (List.range (2 * N + 1)).map fun (i : ℕ) => (i : ℤ) - (N : ℤ)

private theorem mem_side {N : ℕ} {x : ℤ} : x ∈ side N ↔ |x| ≤ (N : ℤ) := by
  simp only [side, List.mem_map, List.mem_range, abs_le]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨lo, hi⟩
    refine ⟨(x + N).toNat, ?_, ?_⟩ <;> omega

private def triple (t : ℤ × ℤ × ℤ) : Mode := ![t.1, t.2.1, t.2.2]

private theorem triple_injective : Function.Injective triple := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

private def box (N : ℕ) : List Mode :=
  (((List.range (N + 1)).map Int.ofNat).product ((side N).product (side N))).map triple

private theorem box_nodup (N : ℕ) : (box N).Nodup := by
  have axis : (side N).Nodup :=
    List.nodup_range.map fun a b h => by omega
  exact ((List.nodup_range.map Int.ofNat_injective).product (axis.product axis)).map triple_injective

private theorem mem_box {N : ℕ} {m : Mode} :
    m ∈ box N ↔ 0 ≤ m 0 ∧ ∀ i, |m i| ≤ (N : ℤ) := by
  unfold box
  constructor
  · intro inside
    obtain ⟨⟨_, y, z⟩, member, rfl⟩ := List.mem_map.mp inside
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_product.mp member).1
    obtain ⟨hy, hz⟩ := List.mem_product.mp (List.mem_product.mp member).2
    have bound := List.mem_range.mp hx
    refine ⟨Int.natCast_nonneg x, fun i => ?_⟩
    fin_cases i
    · change |(x : ℤ)| ≤ (N : ℤ)
      rw [abs_of_nonneg (Int.natCast_nonneg x)]
      omega
    · exact mem_side.mp hy
    · exact mem_side.mp hz
  · rintro ⟨x, bound⟩
    have h := abs_le.mp (bound 0)
    refine List.mem_map.mpr ⟨⟨m 0, m 1, m 2⟩, List.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact List.mem_map.mpr ⟨(m 0).toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg x⟩
    · exact List.mem_product.mpr ⟨mem_side.mpr (bound 1), mem_side.mpr (bound 2)⟩
    · funext i
      fin_cases i <;> rfl

/-- The native sort key: raw coordinate lexicographic order within each integer `ℓ¹` shell. -/
def sortKey (m : Mode) : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ :=
  toLex (indexNorm m, toLex (m 0, toLex (m 1, m 2)))

private theorem sortKey_injective : Function.Injective sortKey := by
  intro a b h
  have x := congrArg (fun k => (ofLex (ofLex k).2).1) h
  have y := congrArg (fun k => (ofLex (ofLex (ofLex k).2).2).1) h
  have z := congrArg (fun k => (ofLex (ofLex (ofLex k).2).2).2) h
  funext i
  fin_cases i <;> assumption

private def accepted (N : ℕ) (m : Mode) : Bool := decide (Positive m ∧ indexNorm m ≤ (N : ℤ))

/-- Models the positive half-box traversal, shell filter and native `(|m|₁, m)` sort. -/
def positiveCatalogue (N : ℕ) : List Mode :=
  ((box N).filter (accepted N)).mergeSort fun a b => decide (sortKey a ≤ sortKey b)

theorem mem_positiveCatalogue {N : ℕ} {m : Mode} :
    m ∈ positiveCatalogue N ↔ m ∈ rawModes N := by
  rw [positiveCatalogue, List.mem_mergeSort, List.mem_filter, mem_rawModes]
  simp only [accepted, decide_eq_true_eq]
  constructor
  · exact And.right
  · rintro ⟨pos, bound⟩
    refine ⟨mem_box.mpr ⟨?_, fun i => ?_⟩, pos, bound⟩
    · unfold Positive at pos
      omega
    · have a := abs_nonneg (m 0)
      have b := abs_nonneg (m 1)
      have c := abs_nonneg (m 2)
      unfold indexNorm at bound
      fin_cases i <;> dsimp <;> omega

theorem positiveCatalogue_nodup (N : ℕ) : (positiveCatalogue N).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr ((box_nodup N).filter (accepted N))

theorem positiveCatalogue_sorted (N : ℕ) :
    (positiveCatalogue N).Pairwise (fun a b => sortKey a ≤ sortKey b) := by
  unfold positiveCatalogue
  simpa only [List.mergeSort, decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun a b : Mode => decide (sortKey a ≤ sortKey b))
      (by simpa only [decide_eq_true_eq] using fun a b c =>
        (le_trans : sortKey a ≤ sortKey b → sortKey b ≤ sortKey c → _))
      (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using fun a b => le_total (sortKey a) (sortKey b))
      ((box N).filter (accepted N)))

/-- The native input and each Taylor `partition_point` cut keep a common positive prefix. -/
theorem positiveCatalogue_prefix {M N : ℕ} (order : M ≤ N) :
    positiveCatalogue M <+: positiveCatalogue N := by
  let rest := (positiveCatalogue N).filter fun m => decide ((M : ℤ) < indexNorm m)
  have mem_rest {m : Mode} : m ∈ rest ↔ m ∈ rawModes N ∧ (M : ℤ) < indexNorm m := by
    simp [rest, mem_positiveCatalogue]
  have disjoint : ∀ a ∈ positiveCatalogue M, ∀ b ∈ rest, indexNorm a < indexNorm b := by
    intro a ha b hb
    exact (mem_rawModes.mp (mem_positiveCatalogue.mp ha)).2.trans_lt (mem_rest.mp hb).2
  have append := List.pairwise_append.mpr ⟨positiveCatalogue_sorted M,
    (positiveCatalogue_sorted N).filter _, fun a ha b hb =>
      (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (disjoint a ha b hb))).le⟩
  have distinct : (positiveCatalogue M ++ rest).Nodup := by
    exact List.nodup_append.mpr ⟨positiveCatalogue_nodup M,
      (positiveCatalogue_nodup N).filter _, fun a ha b hb equal =>
        (ne_of_lt (disjoint a ha b hb)) (congrArg indexNorm equal)⟩
  have same : (positiveCatalogue M ++ rest).toFinset = (positiveCatalogue N).toFinset := by
    ext m
    simp only [List.mem_toFinset, List.mem_append, mem_positiveCatalogue, mem_rest, mem_rawModes]
    have bound : (M : ℤ) ≤ (N : ℤ) := by exact_mod_cast order
    constructor
    · rintro (⟨pos, inside⟩ | ⟨covered, _⟩)
      · exact ⟨pos, inside.trans bound⟩
      · exact covered
    · rintro ⟨pos, inside⟩
      by_cases h : indexNorm m ≤ (M : ℤ)
      · exact Or.inl ⟨pos, h⟩
      · exact Or.inr ⟨⟨pos, inside⟩, lt_of_not_ge h⟩
  exact ⟨rest, List.Perm.eq_of_pairwise (fun a b _ _ h h' => sortKey_injective (le_antisymm h h'))
    append (positiveCatalogue_sorted N)
    (List.perm_of_nodup_nodup_toFinset_eq distinct (positiveCatalogue_nodup N) same)⟩

/-- Native positive row numbers enumerate the exact `Index N` of the norm and trace proofs. -/
noncomputable def positiveIndex (N : ℕ) : Fin (positiveCatalogue N).length ≃ Index N :=
  Equiv.ofBijective (fun i => ⟨(positiveCatalogue N)[i],
    mem_positiveCatalogue.mp (List.getElem_mem _)⟩) <| by
      constructor
      · intro i j h
        exact (positiveCatalogue_nodup N).get_inj_iff.mp (congrArg Subtype.val h)
      · intro m
        obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp (mem_positiveCatalogue.mpr m.property)
        exact ⟨⟨i, hi⟩, Subtype.ext eq⟩

/-- Fold a positive bound or observation over the native row numbers. -/
theorem sum_positiveIndex {A : Type*} [AddCommMonoid A] (N : ℕ) (f : Mode → A) :
    (∑ i : Fin (positiveCatalogue N).length, f (positiveCatalogue N)[i]) =
      ∑ m : Index N, f m.val :=
  Fintype.sum_equiv (positiveIndex N) _ _ fun _ => rfl

/-- The same ordered rows may supply the full-catalogue cap, after one factor of two. -/
theorem sum_carrier_eq_twice_index {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    (f : Mode → ℝ) (even : ∀ l, f (-l) = f l) :
    (∑ l ∈ carrier K N, f l) =
      2 * ∑ i : Fin (positiveCatalogue N).length, f (frequency K (positiveCatalogue N)[i]) := by
  rw [SignedBounds.sum_carrier_eq_twice determinant even]
  congr 1
  refine (Finset.sum_coe_sort (rawModes N) (f ∘ frequency K)).symm.trans ?_
  exact (sum_positiveIndex N (f ∘ frequency K)).symm

/-- The native signed frame lists the positive prefix first, with the same row order in its
negative half. In particular the negative of slot `i` lies at `positive.len() + i`. -/
def signedCatalogue (N : ℕ) : List Mode :=
  positiveCatalogue N ++ (positiveCatalogue N).map Neg.neg

theorem mem_signedCatalogue {N : ℕ} {m : Mode} :
    m ∈ signedCatalogue N ↔ m ≠ 0 ∧ indexNorm m ≤ (N : ℤ) := by
  simp only [signedCatalogue, List.mem_append, List.mem_map, mem_positiveCatalogue, mem_rawModes]
  constructor
  · rintro (⟨pos, bound⟩ | ⟨r, ⟨pos, bound⟩, rfl⟩)
    · exact ⟨positive_nonzero pos, bound⟩
    · exact ⟨neg_ne_zero.mpr (positive_nonzero pos), by rwa [indexNorm_neg]⟩
  · rintro ⟨nonzero, bound⟩
    rcases positive_or_neg nonzero with pos | neg
    · exact Or.inl ⟨pos, bound⟩
    · exact Or.inr ⟨-m, ⟨neg, by rwa [indexNorm_neg]⟩, neg_neg m⟩

theorem signedCatalogue_nodup (N : ℕ) : (signedCatalogue N).Nodup := by
  refine List.nodup_append.mpr ⟨positiveCatalogue_nodup N,
    (positiveCatalogue_nodup N).map neg_injective, ?_⟩
  intro p hp q hmem eq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
  rw [eq] at hp
  exact positive_not_neg ((mem_rawModes.mp (mem_positiveCatalogue.mp hr)).1)
    (mem_rawModes.mp (mem_positiveCatalogue.mp hp)).1

theorem signedCatalogue_positive {N i : ℕ} (h : i < (positiveCatalogue N).length) :
    (signedCatalogue N)[i]? = some (positiveCatalogue N)[i] := by
  rw [signedCatalogue, List.getElem?_append_left h, List.getElem?_eq_some_iff]
  exact ⟨h, rfl⟩

theorem signedCatalogue_negative {N i : ℕ} (h : i < (positiveCatalogue N).length) :
    (signedCatalogue N)[(positiveCatalogue N).length + i]? = some (-(positiveCatalogue N)[i]) := by
  rw [signedCatalogue, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem frequency_mem_carrier_iff {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) (m : Mode) :
    frequency K m ∈ carrier K N ↔ m ∈ signedCatalogue N := by
  rw [mem_signedCatalogue]
  constructor
  · intro inside
    obtain ⟨r, eq, bound⟩ := carrier_raw inside
    rw [frequency_injective determinant eq] at bound
    exact ⟨fun zero => zero_not_carrier determinant (by simpa [zero, frequency] using inside), bound⟩
  · rintro ⟨nonzero, bound⟩
    exact frequency_mem_carrier_of_bound K m (fun zero => nonzero (frequency_injective determinant
      (by simpa [frequency] using zero))) bound

/-- The exact three widened cross-product comparisons in `FrequencyFrame`. -/
def Parallel (p q : Mode) : Prop :=
  p 1 * q 2 = p 2 * q 1 ∧ p 2 * q 0 = p 0 * q 2 ∧ p 0 * q 1 = p 1 * q 0

instance (p q : Mode) : Decidable (Parallel p q) := by
  unfold Parallel
  infer_instance

/-- The second index is the unique lookup of `m - p` in the same signed array. -/
def framePairs (N : ℕ) (m : Mode) : List (ℕ × ℕ) :=
  let modes := signedCatalogue N
  modes.zipIdx.filterMap fun (p, i) =>
    let q := m - p
    (modes.idxOf? q).bind fun j => if Parallel p q then none else some (i, j)

theorem framePairs_nodup (N : ℕ) (m : Mode) : (framePairs N m).Nodup := by
  unfold framePairs List.Nodup
  refine List.pairwise_filterMap.mpr ?_
  have positions : ((signedCatalogue N).zipIdx.map Prod.snd).Nodup := by
    simp [List.nodup_range']
  have distinct := List.pairwise_map.mp positions
  exact distinct.imp (by
    rintro ⟨p, i⟩ ⟨q, j⟩ different a ha b hb
    obtain ⟨k, _, eq⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨l, _, eq'⟩ := Option.bind_eq_some_iff.mp hb
    have first {p : Mode} {i j : ℕ} {x : ℕ × ℕ}
        (h : (if Parallel p (m - p) then none else some (i, j)) = some x) : i = x.1 := by
      split at h
      · contradiction
      · exact congrArg Prod.fst (Option.some.inj h)
    exact fun equal => different ((first eq).trans ((congrArg Prod.fst equal).trans (first eq').symm)))

private theorem lookup_eq_slot {N i : ℕ} {q : Mode} :
    (signedCatalogue N).idxOf? q = some i ↔ (signedCatalogue N)[i]? = some q := by
  rw [List.idxOf?_eq_some_iff, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨inside, eq, _⟩
    exact ⟨inside, eq⟩
  · rintro ⟨inside, eq⟩
    refine ⟨inside, eq, fun j lt eq' => ?_⟩
    have same := (signedCatalogue_nodup N).getElem_inj_iff (hi := lt.trans inside)
      (hj := inside) |>.mp (eq'.trans eq.symm)
    omega

/-- Exact ordered pair coverage, including opposite-sign inputs that feed a smaller output.
Both slots refer to the same signed mode array. -/
theorem mem_framePairs {N i j : ℕ} {m : Mode} :
    (i, j) ∈ framePairs N m ↔ ∃ p q,
      (signedCatalogue N)[i]? = some p ∧ (signedCatalogue N)[j]? = some q ∧
        p + q = m ∧ ¬ Parallel p q := by
  rw [framePairs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, n⟩, hp, equal⟩
    dsimp only at equal
    cases lookup : (signedCatalogue N).idxOf? (m - p) with
    | none => simp [lookup] at equal
    | some k =>
      by_cases parallel : Parallel p (m - p)
      · simp [lookup, parallel] at equal
      · simp only [lookup, Option.bind_some, if_neg parallel, Option.some.injEq, Prod.mk.injEq] at equal
        obtain ⟨rfl, rfl⟩ := equal
        exact ⟨p, m - p, List.mk_mem_zipIdx_iff_getElem?.mp hp, lookup_eq_slot.mp lookup, by abel, parallel⟩
  · rintro ⟨p, q, hp, hq, rfl, nonparallel⟩
    have sub : p + q - p = q := by abel
    exact ⟨(p, i), List.mk_mem_zipIdx_iff_getElem?.mpr hp,
      by simp [sub, lookup_eq_slot.mpr hq, nonparallel]⟩

theorem framePairs_length_le (N : ℕ) (m : Mode) :
    (framePairs N m).length ≤ (signedCatalogue N).length := by
  unfold framePairs
  simpa only [List.length_zipIdx] using List.length_filterMap_le _ (signedCatalogue N).zipIdx

/-- Each nonzero exact convolution output has one signed order-`2N` slot. -/
theorem pair_output {N : ℕ} {p q : Mode} (hp : p ∈ signedCatalogue N) (hq : q ∈ signedCatalogue N)
    (nonzero : p + q ≠ 0) : p + q ∈ signedCatalogue (2 * N) := by
  refine mem_signedCatalogue.mpr ⟨nonzero, (indexNorm_add_le p q).trans ?_⟩
  have bp := (mem_signedCatalogue.mp hp).2
  have bq := (mem_signedCatalogue.mp hq).2
  push_cast
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
/-- The concrete degree-two native input, signed input and output lengths. -/
theorem degreeTwo_lengths : (positiveCatalogue 3).length = 31 ∧
    (signedCatalogue 3).length = 62 ∧ (positiveCatalogue 6).length = 188 := by
  have count (N : ℕ) : (positiveCatalogue N).length = ((box N).filter (accepted N)).length :=
    (List.mergeSort_perm _ _).length_eq
  constructor
  · rw [count]
    decide +kernel
  · constructor
    · simp only [signedCatalogue, List.length_append, List.length_map, count]
      decide +kernel
    · rw [count]
      decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
/-- A pair of higher modes is retained at a lower output across the sign split. -/
theorem opposite_high_inputs : ∃ i j : ℕ, (i, j) ∈ framePairs 3 ![1, 0, 0] ∧
    (signedCatalogue 3)[i]? = some ![1, 2, 0] ∧
    (signedCatalogue 3)[j]? = some ![0, -2, 0] := by
  have p : (![1, 2, 0] : Mode) ∈ signedCatalogue 3 := mem_signedCatalogue.mpr (by decide)
  have q : (![0, -2, 0] : Mode) ∈ signedCatalogue 3 := mem_signedCatalogue.mpr (by decide)
  obtain ⟨i, pi⟩ := List.mem_iff_getElem?.mp p
  obtain ⟨j, qi⟩ := List.mem_iff_getElem?.mp q
  refine ⟨i, j, mem_framePairs.mpr ⟨_, _, pi, qi, ?_, by decide⟩, pi, qi⟩
  funext a
  fin_cases a <;> rfl

private theorem parallel_cross {p q : Mode} (parallel : Parallel p q) (i j : Fin 3) :
    p i * q j = p j * q i := by
  obtain ⟨yz, zx, xy⟩ := parallel
  fin_cases i <;> fin_cases j <;> first | rfl | assumption | symm; assumption

private theorem parallel_kappa {K : IntMatrix} (L : Lengths) {p q : Mode}
    (nonzero : p ≠ 0) (parallel : Parallel p q) :
    ∃ r : ℝ, ∀ i, kappa L (frequency K q) i = r * kappa L (frequency K p) i := by
  have some : ∃ j, p j ≠ 0 := by
    by_contra! none
    exact nonzero (funext none)
  obtain ⟨j, pivot⟩ := some
  have hp : (p j : ℝ) ≠ 0 := by exact_mod_cast pivot
  let r : ℝ := (q j : ℝ) / p j
  have raw (i : Fin 3) : (q i : ℝ) = r * p i := by
    have cross : (p j : ℝ) * q i = (p i : ℝ) * q j := by
      exact_mod_cast parallel_cross parallel j i
    dsimp [r]
    field_simp
    linarith
  have physical (i : Fin 3) : (frequency K q i : ℝ) = r * frequency K p i := by
    simp only [frequency, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [raw a]
    ring
  refine ⟨r, fun i => ?_⟩
  simp only [kappa_apply, physical]
  ring

private theorem dot_scale_wave {L : Lengths} {p q : Mode} {r : ℝ}
    (scale : ∀ i, kappa L q i = r * kappa L p i) (v : EuclideanSpace ℂ (Fin 3)) :
    Bilinear.dot L q v = (r : ℂ) * Bilinear.dot L p v := by
  simp only [Bilinear.dot, scale, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

/-- Both spatial summands removed by the native `parallel` test are exactly zero.
The advection derivative is on `q` and the pressure factors use the output `p+q`. -/
theorem parallel_pair_zero (K : IntMatrix) (L : Lengths) {a b : Coeff} {p q : Mode}
    (solenoidal : Solenoidal L a) (nonzero : p ≠ 0) (parallel : Parallel p q) :
    Bilinear.term L a b (frequency K (p + q)) (frequency K q) = 0 ∧
      Pressure.pair L a b (frequency K (p + q)) (frequency K q) = 0 := by
  obtain ⟨r, related⟩ := parallel_kappa (K := K) L nonzero parallel
  have split : frequency K (p + q) - frequency K q = frequency K p := by
    rw [frequency_add, add_sub_cancel_right]
  have transverse : Bilinear.dot L (frequency K p) (a (frequency K p)) = 0 :=
    solenoidal (frequency K p)
  have output (i : Fin 3) :
      kappa L (frequency K (p + q)) i = (1 + r) * kappa L (frequency K p) i := by
    rw [frequency_add, kappa_add, PiLp.add_apply, related, add_mul, one_mul]
  constructor
  · rw [Bilinear.term, split, dot_scale_wave related, transverse, mul_zero, zero_smul, smul_zero]
  · rw [Pressure.pair, split, dot_scale_wave output, transverse, mul_zero, zero_mul]

/-- The physical second input of a stored pair. `mem_framePairs` supplies the slot bound
on this use of the accessor. -/
def secondFrequency (K : IntMatrix) (N : ℕ) (ij : ℕ × ℕ) : Mode :=
  frequency K ((signedCatalogue N)[ij.2]?.getD 0)

private theorem physical_preimage {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    {l : Mode} (inside : l ∈ carrier K N) : ∃ r ∈ signedCatalogue N, frequency K r = l := by
  obtain ⟨r, eq, _⟩ := carrier_raw inside
  exact ⟨r, (frequency_mem_carrier_iff determinant r).mp (eq ▸ inside), eq⟩

private theorem pair_second_inj {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) (m : Mode) :
    Set.InjOn (secondFrequency K N) {ij | ij ∈ framePairs N m} := by
  intro x h y h' eq
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := y
  obtain ⟨p, q, pi, qi, add, _⟩ := mem_framePairs.mp h
  obtain ⟨p', q', pi', qi', add', _⟩ := mem_framePairs.mp h'
  simp only [secondFrequency, qi, qi', Option.getD_some] at eq
  obtain rfl : q = q' := frequency_injective determinant eq
  obtain rfl : p = p' := add_right_cancel (add.trans add'.symm)
  obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp pi
  obtain ⟨hi', ei'⟩ := List.getElem?_eq_some_iff.mp pi'
  obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp qi
  obtain ⟨hj', ej'⟩ := List.getElem?_eq_some_iff.mp qi'
  exact Prod.ext ((signedCatalogue_nodup N).getElem_inj_iff.mp (ei.trans ei'.symm))
    ((signedCatalogue_nodup N).getElem_inj_iff.mp (ej.trans ej'.symm))

private theorem pair_image_subset {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) (m : Mode) :
    ((framePairs N m).toFinset.image (secondFrequency K N)) ⊆ carrier K N := by
  intro l inside
  obtain ⟨⟨i, j⟩, mem, rfl⟩ := Finset.mem_image.mp inside
  obtain ⟨p, q, _, hq, _, _⟩ := mem_framePairs.mp (List.mem_toFinset.mp mem)
  simpa only [secondFrequency, hq, Option.getD_some] using
    (frequency_mem_carrier_iff determinant q).mpr (List.mem_iff_getElem?.mpr ⟨j, hq⟩)

private theorem omitted_pair {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) (m : Mode)
    {l : Mode} (inside : l ∈ carrier K N)
    (omitted : l ∉ (framePairs N m).toFinset.image (secondFrequency K N)) :
    frequency K m - l ∉ carrier K N ∨ ∃ p q, frequency K p = frequency K m - l ∧
      frequency K q = l ∧ p ≠ 0 ∧ p + q = m ∧ Parallel p q := by
  by_cases left : frequency K m - l ∈ carrier K N
  · obtain ⟨p, hp, eqp⟩ := physical_preimage determinant left
    obtain ⟨q, hq, eqq⟩ := physical_preimage determinant inside
    have add : p + q = m := frequency_injective determinant (by rw [frequency_add, eqp, eqq, sub_add_cancel])
    refine Or.inr ⟨p, q, eqp, eqq, (mem_signedCatalogue.mp hp).1, add, ?_⟩
    by_contra nonparallel
    obtain ⟨i, pi⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨j, qi⟩ := List.mem_iff_getElem?.mp hq
    exact omitted (Finset.mem_image.mpr ⟨(i, j), List.mem_toFinset.mpr
      (mem_framePairs.mpr ⟨p, q, pi, qi, add, nonparallel⟩), by simpa [secondFrequency, qi] using eqq⟩)
  · exact Or.inl left

private theorem sum_framePairs {A : Type*} [AddCommMonoid A] {K : IntMatrix} {N : ℕ}
    (determinant : K.det ≠ 0) (m : Mode) (f : Mode → A)
    (zero : ∀ l ∈ carrier K N, l ∉ (framePairs N m).toFinset.image (secondFrequency K N) → f l = 0) :
    ∑ l ∈ carrier K N, f l = ((framePairs N m).map fun ij => f (secondFrequency K N ij)).sum := by
  classical
  rw [← List.sum_toFinset _ (framePairs_nodup N m)]
  rw [← Finset.sum_image (f := f) (fun a ha b hb => pair_second_inj determinant m
    (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb))]
  exact (Finset.sum_subset (pair_image_subset determinant m) zero).symm

/-- The complete ordered convection and pressure sums over the signed catalogue. Off-support
and parallel terms vanish, so the lists can be folded exactly in native pair order. -/
theorem frame_sums {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0) (L : Lengths)
    {a b : Coeff} (left : OnCarrier (carrier K N) a) (right : OnCarrier (carrier K N) b)
    (solenoidal : Solenoidal L a) (m : Mode) :
    let l := frequency K m
    let pairs := framePairs N m
    let q := secondFrequency K N
    Bilinear.B L a b l = Bilinear.leray L l ((pairs.map fun ij => Bilinear.term L a b l (q ij)).sum) ∧
      Pressure.pressure L a b l = -((pairs.map fun ij => Pressure.pair L a b l (q ij)).sum) /
        ((‖kappa L l‖ ^ 2 : ℝ) : ℂ) := by
  intro l pairs q
  have zero (k : Mode) (inside : k ∈ carrier K N) (outside : k ∉ pairs.toFinset.image q) :
      Bilinear.term L a b l k = 0 ∧ Pressure.pair L a b l k = 0 := by
    rcases omitted_pair determinant m inside outside with off | ⟨p, r, _, eq, nonzero, add, parallel⟩
    · have vanished : a (l - k) = 0 := left _ off
      simp [Bilinear.term, Pressure.pair, Bilinear.dot, vanished]
    · have result := parallel_pair_zero K L (a := a) (b := b) solenoidal nonzero parallel
      rwa [add, eq] at result
  constructor
  · rw [Bilinear.B, Residual.convolve_eq_sum right, sum_framePairs determinant m _ (fun k hi ho =>
      (zero k hi ho).1)]
  · rw [FinitePressureNormal.pressure_eq_sum right, sum_framePairs determinant m _ (fun k hi ho =>
      (zero k hi ho).2)]

/-- Recovered pressure in the exact signed-row fold can use the checked order-three pair list.
The same list also applies to each bilinear residual power by `frame_sums`. -/
theorem recovered_eq_pairs (nu t : ℝ) (m : Mode) :
    let z := DegreeTwoSignedRow.plain nu Lattice.fixtureLengths t
    let l := frequency Lattice.fixtureK m
    DegreeTwoSignedRow.recovered nu Lattice.fixtureLengths t l =
      (-((framePairs 3 m).map fun ij => Pressure.pair Lattice.fixtureLengths z z l
        (secondFrequency Lattice.fixtureK 3 ij)).sum /
        ((‖kappa Lattice.fixtureLengths l‖ ^ 2 : ℝ) : ℂ)).re := by
  intro z l
  let U := initialField Lattice.fixtureK 0 PrimarySeeds.amplitudes
  let c := DegreeTwoTaylor.coefficients nu Lattice.fixtureLengths U
  have determinant : Lattice.fixtureK.det ≠ 0 := by rw [Lattice.fixtureK_det]; norm_num
  have seed : OnCarrier (carrier Lattice.fixtureK 1) U := initialField_onCarrier le_rfl _ _ _
  have initial : Solenoidal Lattice.fixtureLengths U := by
    intro l
    by_cases inside : l ∈ carrier Lattice.fixtureK 1
    · obtain ⟨r, _, rfl⟩ := physical_preimage determinant inside
      have phase := PhaseTransfer.initial_hasPhase determinant PrimarySeeds.turns PrimarySeeds.amplitudes r
      change PrimarySeeds.velocity (frequency Lattice.fixtureK r) =
        Residual.phase (fun j => (PrimarySeeds.turns j : ℝ)) r • U (frequency Lattice.fixtureK r) at phase
      have divergence := PrimarySeeds.velocity_solenoidal (frequency Lattice.fixtureK r)
      change Bilinear.dot Lattice.fixtureLengths (frequency Lattice.fixtureK r)
        (PrimarySeeds.velocity (frequency Lattice.fixtureK r)) = 0 at divergence
      rw [phase, Residual.dot_complex_smul] at divergence
      exact (mul_eq_zero.mp divergence).resolve_left (fun zero => by
        have unit := Residual.norm_phase (fun j => (PrimarySeeds.turns j : ℝ)) r
        simp [zero] at unit)
    · simp [seed l inside]
  have finite : OnCarrier (carrier Lattice.fixtureK 3) z := by
    change OnCarrier _ (PhysicalTimePolynomial.value c t)
    rw [PhysicalTimePolynomial.value_eq]
    exact Residual.polynomial_onCarrier (DegreeTwoTaylor.coefficients_catalogue determinant seed nu _) t
  have solenoidal : Solenoidal Lattice.fixtureLengths z := by
    change Solenoidal _ (PhysicalTimePolynomial.value c t)
    rw [PhysicalTimePolynomial.value_eq, Residual.polynomial_four]
    have coeff := DegreeTwoTaylor.coefficients_solenoidal initial nu
    have scale {a : Coeff} (ha : Solenoidal Lattice.fixtureLengths a) (r : ℝ) :
        Solenoidal Lattice.fixtureLengths (r • a) := by
      intro k
      change Bilinear.dot Lattice.fixtureLengths k ((r : ℂ) • a k) = 0
      rw [Residual.dot_complex_smul, show Bilinear.dot Lattice.fixtureLengths k (a k) = 0 from ha k, mul_zero]
    exact Local.Solenoidal.add (Local.Solenoidal.add (Local.Solenoidal.add (coeff 0) (scale (coeff 1) t))
      (scale (coeff 2) (t ^ 2))) (scale (coeff 3) (t ^ 3))
  exact congrArg Complex.re (frame_sums (N := 3) determinant _ finite finite solenoidal m).2

end Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.positiveCatalogue_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.positiveCatalogue_prefix

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.sum_carrier_eq_twice_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.sum_carrier_eq_twice_index

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.degreeTwo_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.degreeTwo_lengths

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.mem_framePairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.mem_framePairs

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.pair_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.pair_output

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.opposite_high_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.opposite_high_inputs

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.parallel_pair_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.parallel_pair_zero

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.frame_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.frame_sums

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.recovered_eq_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCatalogue.recovered_eq_pairs
