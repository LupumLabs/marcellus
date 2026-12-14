import Max.Arithmetic.DyadicFilter

/-! Integral lattices with a common determinant threshold. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial Submodule

set_option autoImplicit false

noncomputable section

variable {ι : Type*} {n V k : ℕ} {h : ℤ}

/-- Keep the value columns and doubles of the ambient lattice, then lift
the forward differences of the filtered generator. -/
def filteredSpan (n : ℕ) (h : ℤ) (F : Binary[X]) : Submodule ℤ (Space n) :=
  preimage n h (channel n h F)

theorem span_zero : filteredSpan n h 0 = span ℤ (Set.range (listColumn n h false)) := by
  rw [filteredSpan, channel_zero, list_span]
  rfl

theorem span_one : filteredSpan n h 1 = span ℤ (Set.range (point n h)) := by
  rw [filteredSpan, channel_one, point_span, list_span]
  simp only [middle, if_true, map_add, residue]

private theorem preimage_order {P R : Submodule Binary (Q n h)} :
    preimage n h P ≤ preimage n h R ↔ P ≤ R := by
  constructor
  · intro sub y hy
    obtain ⟨v, rfl⟩ := (relations n h).mkQ_surjective y
    obtain ⟨w, hw, he⟩ := sub (show v.val ∈ preimage n h P from ⟨v, hy, rfl⟩)
    have : w = v := Subtype.ext he
    subst w
    exact hw
  rintro sub _ ⟨v, hv, rfl⟩
  exact ⟨v, sub hv, rfl⟩

private theorem pool_span (f : ι → Binary[X]) (a : ι) :
    (⨆ i, filteredSpan n h (f i)) = preimage n h (⨆ i, channel n h (f i)) := by
  let L := ⨆ i, filteredSpan n h (f i)
  have mem (i : ι) (v : lattice n h) (hv : reduce n h v ∈ channel n h (f i)) : v.val ∈ L :=
    (le_iSup (fun j => filteredSpan n h (f j)) i) (show v.val ∈ filteredSpan n h (f i) from
      ⟨v, hv, rfl⟩)
  apply le_antisymm (iSup_le fun i => preimage_order.mpr (le_iSup _ i))
  rintro _ ⟨v, hv, rfl⟩
  change reduce n h v ∈ ⨆ i, channel n h (f i) at hv
  refine iSup_induction _ (motive := fun y => ∀ w : lattice n h, reduce n h w = y → w.val ∈ L)
    hv ?_ ?_ ?_ v rfl
  · rintro i _ hy w rfl
    exact mem i w hy
  · intro w hw
    exact mem a w (by rw [hw]; exact zero_mem _)
  intro x y hx hy w hw
  obtain ⟨u, hu⟩ := (relations n h).mkQ_surjective x
  change reduce n h u = x at hu
  have he : reduce n h (w - u) = y := by rw [map_sub, hw, hu, add_sub_cancel_left]
  simpa using L.add_mem (hy _ he) (hx _ hu)

/-- Divisibility at k bits above the ambient depth for arbitrary mixtures
of columns from a nonempty family. The anchor a can be any member. -/
theorem pool_threshold (hn : 1 ≤ n) (hv : 3 ≤ V) (f : ι → Binary[X]) (a : ι) :
    (∀ v : DyadicBlock.Index n → Space n, (∀ i, v i ∈ ⨆ j, filteredSpan n (2 ^ V) (f j)) →
      (2 : ℤ) ^ (ambientDepth n V + k) ∣ (Matrix.of v).det) ↔
    k ≤ (if (f a).coeff 0 = 0 then simplified n (2 ^ V) else coupled n (2 ^ V)) ∧
      ∀ i j, j < k → (f i).coeff j = (f a).coeff j := by
  rw [← index_iff, pool_span f a, preimage_index, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← show ambientIndex n (2 ^ V) = Nat.card (Space n ⧸ lattice n (2 ^ V)) from rfl]
  rw [depth_iff_index hn hv, Nat.add_le_add_iff_left, pool_cost f a, channel_cost hn hv]

theorem span_le (hn : 1 ≤ n) (hv : 3 ≤ V) (F G : Binary[X]) :
    filteredSpan n (2 ^ V) G ≤ filteredSpan n (2 ^ V) F ↔
      ∀ i < (if F.coeff 0 = 0 then simplified n (2 ^ V) else coupled n (2 ^ V)),
        G.coeff i = F.coeff i := by
  rw [filteredSpan, filteredSpan, preimage_order, channel_subset, channel_cost hn hv]

private def encode (x : Fin k → Binary) : Binary[X] :=
  ∑ i, monomial i.val (x i)

private theorem encode_coeff (x : Fin k → Binary) (i : Fin k) :
    (encode x).coeff i.val = x i := by
  rw [encode, finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  intro j _ hne
  rw [coeff_monomial, if_neg (mt Fin.ext hne)]

/-- In the deletion regime the first s taps independently label exactly
2^s incomparable lattices, where s is the cost of the simplified list. -/
theorem span_count (hn : 1 ≤ n) (hv : 3 ≤ V) (ok : 4 ≤ V ∨ Even n) :
    Nat.card (Set.range (filteredSpan n (2 ^ V))) = 2 ^ simplified n (2 ^ V) := by
  have hd : simplified n (2 ^ V) = coupled n (2 ^ V) := by
    rcases hv.eq_or_lt with rfl | ht
    · have he : Even n := ok.resolve_left (by decide)
      change simplified n 8 = coupled n 8
      rw [three_cost hn, Nat.even_iff.mp he, Nat.add_zero]
    exact deletion_cost hn ht
  let s := simplified n (2 ^ V)
  have eq (F G : Binary[X]) : filteredSpan n (2 ^ V) G = filteredSpan n (2 ^ V) F ↔
      ∀ i : Fin s, G.coeff i.val = F.coeff i.val := by
    rw [le_antisymm_iff, span_le hn hv, span_le hn hv, ← hd, ite_self, ite_self]
    exact ⟨fun h i => h.1 _ i.isLt, fun e =>
      ⟨fun i hi => e ⟨i, hi⟩, fun i hi => (e ⟨i, hi⟩).symm⟩⟩
  let g : (Fin s → Binary) → Set.range (filteredSpan n (2 ^ V)) :=
    fun x => ⟨_, encode x, rfl⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y hxy
      funext i
      simpa only [encode_coeff] using (eq (encode y) (encode x)).mp (congrArg Subtype.val hxy) i
    rintro ⟨_, F, rfl⟩
    refine ⟨fun i => F.coeff i.val, Subtype.ext ((eq F _).mpr fun i => ?_)⟩
    exact encode_coeff (fun i : Fin s => F.coeff i.val) i
  rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_fun, Nat.card_fin, Nat.card_zmod]

/-- The sharp rank period is also detected by the maximum number of
distinct filtered lattices. -/
theorem full_count_iff (hn : 1 ≤ n) (hv : 4 ≤ V) :
    Nat.card (Set.range (filteredSpan n (2 ^ V))) = 2 ^ n ↔ period V ∣ n := by
  rw [span_count hn (by omega) (.inl hv), (Nat.pow_right_injective (by decide : 2 ≤ 2)).eq_iff]
  have h₃ : 3 ≤ V := by omega
  constructor
  · intro he
    have hs : simplified n (2 ^ V) ≤ q n (2 ^ V) := by
      rw [simplified, ← channel_zero]
      exact channel_cost_le _
    exact (q_full_iff hv).mp (le_antisymm (q_le _ _) (he.ge.trans hs))
  intro hm
  obtain ⟨hp, _, _, hd⟩ := (full_ranks_iff hn h₃).mpr hm
  have := simplified_add n (2 ^ V)
  omega

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
