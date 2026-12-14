import Navier.HangingFaceFlux.Quadtree.DualGap

/-! Integral zero-gap duals of `DualGap` at a word optimum. A candidate `u` and a target `q` have
their mismatch in `S⁻¹ ℤ` on every slot of a tiling `L` of depth `D`, and some dual of the class
has gap zero at `u` and `q`. Then gap zero pins every residual to zero, and on every slot read by
`traceFlux` the zero residual is the slot identity `slot_identity`, called (R):
`traceFlux - side K * potential K = sgn s * side K ^ 2 * (2 (u - q)_s + (u - q)_s̄) / 6`.

* Hanging-sum class (`hangingSum_dual_scale`): on every tiling, with no balance hypothesis, a
  common shift of the given dual is a hanging-sum dual with gap zero whose potentials and traces
  on the leaves lie in `(6 * 2 ^ D * S)⁻¹ ℤ`.
* Strong class (`strong_dual_scale`): on a tiling that is `Balanced`, a common shift of the given
  dual, with the slots that `traceFlux` never reads set to zero, is a strong dual with gap zero
  whose potentials and traces on the leaves lie in `(6 * 2 ^ (D + 1) * S)⁻¹ ℤ`.
* `strong_dual_primes`, `hangingSum_dual_primes`, through `prime_of_scale`: a prime dividing the
  denominator of a potential or trace of these duals on a leaf is `2`, `3` or a prime of `S`.
* `weak_iff_hangingSum_of_tiles`: on a balanced tiling `Weak` and `HangingSum` agree, by the
  geometry of hanging sides (`hanging_side`).

The proofs follow a chain of side adjacencies through the tiling (`tiles_connected`). Across an
equal-level side two potentials differ by an element of `(6 * 2 ^ D * S)⁻¹ ℤ`
(`equal_level_step`); across a hanging side the coarse potential differs from each fine one by an
element of `(2 * (6 * 2 ^ D * S))⁻¹ ℤ` (`hanging_step`), because (R) there averages the traces of
the two fine leaves, which are joined by an equal-level side (`fine_neighbours_inLat`). -/

namespace Navier.HangingFaceFlux.Quadtree.DualScale

open RepairContract.OldOptimum (Side)
open Cell DualGap

/-! ## Lattices -/

/-- `x ∈ N⁻¹ ℤ`: `x = z / N` for an integer `z`. For `N = 0` only `x = 0` qualifies, since
division by zero is zero in `ℚ`. -/
def InLat (N x : ℚ) : Prop := ∃ z : ℤ, x = z / N

theorem inLat_zero (N : ℚ) : InLat N 0 := ⟨0, by simp⟩

theorem InLat.add {N x y : ℚ} (hx : InLat N x) (hy : InLat N y) : InLat N (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; rw [add_div]⟩

theorem InLat.neg {N x : ℚ} (hx : InLat N x) : InLat N (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by push_cast; rw [neg_div]⟩

theorem InLat.sub {N x y : ℚ} (hx : InLat N x) (hy : InLat N y) : InLat N (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem InLat.congr {N x y : ℚ} (hx : InLat N x) (h : x = y) : InLat N y := h ▸ hx

theorem InLat.intMul {N x : ℚ} (hx : InLat N x) (z : ℤ) : InLat N (z * x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨z * a, by push_cast; rw [mul_div_assoc]⟩

/-- `N⁻¹ ℤ ⊆ (k N)⁻¹ ℤ` for a nonzero natural `k`. -/
theorem InLat.mul_nat {N x : ℚ} (hx : InLat N x) {k : ℕ} (hk : k ≠ 0) : InLat (k * N) x := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨k * a, ?_⟩
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hk)]

theorem InLat.two_mul {N x : ℚ} (hx : InLat N x) : InLat (2 * N) x := by
  simpa using hx.mul_nat (k := 2) two_ne_zero

theorem InLat.four_mul {N x : ℚ} (hx : InLat N x) : InLat (4 * N) x := by
  simpa using hx.mul_nat (k := 4) (by norm_num)

theorem InLat.quarter {N x : ℚ} (hx : InLat N (4 * x)) : InLat (4 * N) x := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  rw [mul_comm (4 : ℚ) N, ← div_div, ← ha]
  ring

theorem InLat.half {N x : ℚ} (hx : InLat N (2 * x)) : InLat (2 * N) x := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ?_⟩
  rw [mul_comm (2 : ℚ) N, ← div_div, ← ha]
  ring

/-- A rational whose product with `S ≠ 0` has denominator `1` lies in `S⁻¹ ℤ`. -/
theorem words_of_den {S : ℕ} (hS : S ≠ 0) {x : ℚ} (h : (x * S).den = 1) :
    ∃ z : ℤ, x = z / S := by
  refine ⟨(x * S).num, ?_⟩
  rw [Rat.coe_int_num_of_den_eq_one h]
  have : (S : ℚ) ≠ 0 := by exact_mod_cast hS
  field_simp

theorem InLat.sum {ι : Type*} {N : ℚ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, InLat N (f i)) :
    InLat N (∑ i ∈ s, f i) :=
  Finset.sum_induction f (InLat N) (fun _ _ => InLat.add) (inLat_zero N) h

/-- Differences of a function lying in a lattice form a reflexive, symmetric and transitive
relation. -/
theorem inLat_diff_refl (N : ℚ) {α : Type*} (φ : α → ℚ) (A : α) : InLat N (φ A - φ A) :=
  (inLat_zero N).congr (sub_self _).symm

theorem inLat_diff_trans {N : ℚ} {α : Type*} {φ : α → ℚ} {A B C : α} (h1 : InLat N (φ A - φ B))
    (h2 : InLat N (φ B - φ C)) : InLat N (φ A - φ C) :=
  (h1.add h2).congr (by ring)

theorem inLat_diff_symm {N : ℚ} {α : Type*} {φ : α → ℚ} {A B : α} (h : InLat N (φ A - φ B)) :
    InLat N (φ B - φ A) :=
  h.neg.congr (by ring)

/-! ## Gap zero and the slot identity -/

theorem axis_zero {a b : ℚ} (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have ha : a ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg b, sq_nonneg (a - b)]) (sq_nonneg a)
  have hb : b ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg a, sq_nonneg (a - b)]) (sq_nonneg b)
  exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ha,
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb⟩

/-- Gap zero pins every residual of a cell of `L` to zero. -/
theorem residual_eq_zero {D : ℕ} {L : List Cell} {u q : Field} {dual : Dual}
    (h : gap D L u q dual = 0) {K : Cell} (hK : K ∈ L) (s : Side) :
    residual D L u q dual K s = 0 := by
  have hle : ∀ M ∈ L, leafGap D L u q dual M = 0 := by
    intro M hM
    have hsum : ∀ x ∈ L.map (leafGap D L u q dual), 0 ≤ x := by
      intro x hx
      obtain ⟨M', _, rfl⟩ := List.mem_map.1 hx
      exact leafGap_nonneg D L u q dual M'
    exact le_antisymm ((List.single_le_sum hsum _ (List.mem_map_of_mem hM)).trans h.le)
      (leafGap_nonneg D L u q dual M)
  have h0 := hle K hK
  unfold leafGap at h0
  have hs : side K ^ 2 ≠ 0 := pow_ne_zero 2 (side_pos K).ne'
  have hi : invForm (residual D L u q dual K) = 0 := by
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · linarith
    · exact absurd h1 hs
  unfold invForm at hi
  set r := residual D L u q dual K
  have hx : r .west ^ 2 - r .west * r .east + r .east ^ 2 = 0 := by
    nlinarith [sq_nonneg (r .west - r .east), sq_nonneg (r .west), sq_nonneg (r .east),
      sq_nonneg (r .south - r .north), sq_nonneg (r .south), sq_nonneg (r .north)]
  have hy : r .south ^ 2 - r .south * r .north + r .north ^ 2 = 0 := by linarith
  obtain ⟨h1, h2⟩ := axis_zero hx
  obtain ⟨h3, h4⟩ := axis_zero hy
  cases s <;> assumption

/-- (R): a zero residual on slot `s` of `K` reads
`traceFlux - side K * potential K = sgn s * side K ^ 2 * (2 (u - q)_s + (u - q)_s̄) / 6`. -/
theorem slot_identity {D : ℕ} {L : List Cell} {u q : Field} {dual : Dual} {K : Cell} {s : Side}
    (h : residual D L u q dual K s = 0) :
    traceFlux (squareIncidence D) L.toFinset dual.trace K s - side K * dual.potential K =
      sgn s * (side K ^ 2 * (2 * (u K s - q K s) + (u K (opposite s) - q K (opposite s))) / 6) := by
  unfold DualGap.residual dualSlot at h
  cases s <;> simp only [sgn] at h ⊢ <;> linarith

/-! ## Slots read by their own trace -/

/-- Every leaf of `L` meeting side `s` of `K` has level at most `K.l`. Then `traceFlux` reads the
trace of `K` on that slot (`traceFlux_of_readOwn`). On a tiling, a slot failing it meets only
strictly finer leaves (`finer_of_hanging`), whose traces `traceFlux` reads instead. -/
def ReadOwn (D : ℕ) (L : List Cell) (K : Cell) (s : Side) : Prop :=
  ∀ M ∈ L, SideAdj D K s M → M.l ≤ K.l

instance (D : ℕ) (L : List Cell) (K : Cell) (s : Side) : Decidable (ReadOwn D L K s) := by
  unfold ReadOwn; infer_instance

theorem traceFlux_of_readOwn {D : ℕ} {L : List Cell}
    (hcov : (squareIncidence D).Covers L.toFinset) {K : Cell} (hK : K ∈ L) {s : Side}
    (hr : ReadOwn D L K s) (t : Field) :
    traceFlux (squareIncidence D) L.toFinset t K s = side K * t K s := by
  unfold traceFlux
  split_ifs with hb
  · rfl
  · rw [hcov K (List.mem_toFinset.2 hK) s hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM => ?_
    split_ifs with ha
    · rw [carried, if_pos (hr M (List.mem_toFinset.1 hM) ha)]
    · simp

/-- For a level `l ≤ D`, `2 ^ (-l) * (2 a / S + b / S) / 6 ∈ (6 * 2 ^ D * S)⁻¹ ℤ`. -/
theorem inLat_level {D S l : ℕ} (hl : l ≤ D) (a b : ℤ) :
    InLat (6 * 2 ^ D * S) (1 / 2 ^ l * (2 * ((a : ℚ) / S) + (b : ℚ) / S) / 6) := by
  refine ⟨(2 * a + b) * 2 ^ (D - l), ?_⟩
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · have hS' : (S : ℚ) ≠ 0 := by positivity
    have e : (2 : ℚ) ^ D = 2 ^ l * 2 ^ (D - l) := by rw [← pow_add]; congr 1; omega
    rw [e]
    push_cast
    field_simp

/-- On a cell of level at most `D`, `side K * (2 a / S + b / S) / 6 ∈ (6 * 2 ^ D * S)⁻¹ ℤ`. -/
theorem inLat_mass {D S : ℕ} {K : Cell} (hK : K.l ≤ D) (a b : ℤ) :
    InLat (6 * 2 ^ D * S) (side K * (2 * ((a : ℚ) / S) + (b : ℚ) / S) / 6) :=
  inLat_level hK a b

/-- The common hypotheses: a tiling, a mismatch in `S⁻¹ ℤ` on every slot of a leaf, and zero
residuals on every slot of a leaf. -/
structure Setting (D S : ℕ) (L : List Cell) (u q : Field) (dual : Dual) : Prop where
  tiles : Tiles D L
  words : ∀ K ∈ L, ∀ s, ∃ z : ℤ, u K s - q K s = z / S
  zero : ∀ K ∈ L, ∀ s, residual D L u q dual K s = 0

/-- `sgn s` times the mass term of `inLat_mass` lies in the same lattice. -/
theorem inLat_sgn_mass {D S : ℕ} {K : Cell} (hK : K.l ≤ D) (a b : ℤ) (s : Side) :
    InLat (6 * 2 ^ D * S) (sgn s * (side K * (2 * ((a : ℚ) / S) + (b : ℚ) / S) / 6)) := by
  have hm := inLat_mass (S := S) hK a b
  cases s <;> simp only [sgn]
  · exact (hm.neg).congr (by ring)
  · exact hm.congr (by ring)
  · exact (hm.neg).congr (by ring)
  · exact hm.congr (by ring)

/-- On a slot whose integrated trace is `side K` times the trace of `K` there, trace minus
potential lies in `(6 * 2 ^ D * S)⁻¹ ℤ`. -/
theorem inLat_of_traceFlux {D S : ℕ} {L : List Cell} {u q : Field} {dual : Dual}
    (hs : Setting D S L u q dual) {K : Cell} (hK : K ∈ L) {s : Side}
    (htf : traceFlux (squareIncidence D) L.toFinset dual.trace K s = side K * dual.trace K s) :
    InLat (6 * 2 ^ D * S) (dual.trace K s - dual.potential K) := by
  have hR := slot_identity (hs.zero K hK s)
  rw [htf] at hR
  obtain ⟨a, ha⟩ := hs.words K hK s
  obtain ⟨b, hb⟩ := hs.words K hK (opposite s)
  rw [ha, hb] at hR
  have hside := (side_pos K).ne'
  have e : dual.trace K s - dual.potential K =
      sgn s * (side K * (2 * ((a : ℚ) / S) + (b : ℚ) / S) / 6) := by
    apply mul_left_cancel₀ hside
    linear_combination hR
  rw [e]
  exact inLat_sgn_mass (hs.tiles.1 K hK).1 a b s

/-- On a slot read by its own trace, trace minus potential lies in `(6 * 2 ^ D * S)⁻¹ ℤ`. -/
theorem readOwn_inLat {D S : ℕ} {L : List Cell} {u q : Field} {dual : Dual}
    (hs : Setting D S L u q dual) {K : Cell} (hK : K ∈ L) {s : Side} (hr : ReadOwn D L K s) :
    InLat (6 * 2 ^ D * S) (dual.trace K s - dual.potential K) :=
  inLat_of_traceFlux hs hK (traceFlux_of_readOwn (covers_of_tiles hs.tiles) hK hr dual.trace)

/-! ## Geometry of a tiling -/

theorem tanStart_opposite (D : ℕ) (s : Side) (M : Cell) :
    tanStart D (opposite s) M = tanStart D s M := by
  cases s <;> rfl

/-- If side `s` of `K` meets `M` and `M` is not finer, the run of `K` along that side lies in the
run of `M`. -/
theorem tan_contained {D : ℕ} {K M : Cell} {s : Side} (hKM : SideAdj D K s M) (hle : M.l ≤ K.l) :
    tanStart D s M ≤ tanStart D s K ∧ tanStart D s K + K.w D ≤ tanStart D s M + M.w D := by
  have d1 := w_dvd (D := D) (Q := K) (c := M) hle
  have dx := w_dvd_x0 (D := D) (Q := K) (c := M) hle
  have dy := w_dvd_y0 (D := D) (Q := K) (c := M) hle
  have dxK := w_dvd_x0 (D := D) (Q := K) (c := K) le_rfl
  have dyK := w_dvd_y0 (D := D) (Q := K) (c := K) le_rfl
  cases s <;> simp only [SideAdj] at hKM <;> simp only [tanStart]
  · exact ⟨by by_contra h; have := aligned_le dyK dy (by omega); omega,
      aligned_le dyK (Nat.dvd_add dy d1) hKM.2.1⟩
  · exact ⟨by by_contra h; have := aligned_le dyK dy (by omega); omega,
      aligned_le dyK (Nat.dvd_add dy d1) hKM.2.1⟩
  · exact ⟨by by_contra h; have := aligned_le dxK dx (by omega); omega,
      aligned_le dxK (Nat.dvd_add dx d1) hKM.2.1⟩
  · exact ⟨by by_contra h; have := aligned_le dxK dx (by omega); omega,
      aligned_le dxK (Nat.dvd_add dx d1) hKM.2.1⟩

/-- In a separated list, a side of `K` that meets a leaf `M` of level at most `K.l` meets no other
leaf. -/
theorem sideAdj_unique {D : ℕ} {L : List Cell} (hsep : Separated D L) {K M N : Cell}
    (hM : M ∈ L) (hN : N ∈ L) {s : Side} (hKM : SideAdj D K s M) (hle : M.l ≤ K.l)
    (hKN : SideAdj D K s N) : N = M := by
  by_contra hne
  apply hsep N hN M hM hne
  obtain ⟨c1, c2⟩ := tan_contained hKM hle
  have := K.w_pos D
  have := M.w_pos D
  have := N.w_pos D
  unfold Overlap
  cases s <;> simp only [SideAdj] at hKM hKN <;> simp only [tanStart] at c1 c2 <;> omega

/-- On a tiling, a slot of `K` meeting a leaf of level at most `K.l` is read by its own trace. -/
theorem readOwn_of_le {D : ℕ} {L : List Cell} (ht : Tiles D L) {K M : Cell} (hM : M ∈ L)
    {s : Side} (hKM : SideAdj D K s M) (hle : M.l ≤ K.l) : ReadOwn D L K s := by
  intro N hN hKN
  rw [sideAdj_unique (separated_of_tiles ht) hM hN hKM hle hKN]
  exact hle

/-- On a tiling, a slot of `K` meeting a strictly finer leaf meets only strictly finer leaves. -/
theorem finer_of_hanging {D : ℕ} {L : List Cell} (ht : Tiles D L) {K M N : Cell} (hM : M ∈ L)
    (hN : N ∈ L) {s : Side} (hKM : SideAdj D K s M) (hlt : K.l < M.l) (hKN : SideAdj D K s N) :
    K.l < N.l := by
  by_contra h
  have := sideAdj_unique (separated_of_tiles ht) hN hM hKN (by omega) hKM
  subst this
  omega

/-! ## Equal-level sides -/

/-- Across an equal-level side the potentials of a strong dual with zero residuals differ by an
element of `(6 * 2 ^ D * S)⁻¹ ℤ`. -/
theorem equal_level_step {D S : ℕ} {L : List Cell} {u q : Field} {dual : Dual}
    (hs : Setting D S L u q dual) (hdual : StrongDual D L dual) {K M : Cell} (hK : K ∈ L)
    (hM : M ∈ L) {s : Side} (hadj : SideAdj D K s M) (hl : M.l = K.l) :
    InLat (6 * 2 ^ D * S) (dual.potential K - dual.potential M) := by
  have hadj' : SideAdj D M (opposite s) K := sideAdj_opposite.1 hadj
  have e1 := readOwn_inLat hs hK (readOwn_of_le hs.tiles hM hadj hl.le)
  have e2 := readOwn_inLat hs hM (readOwn_of_le hs.tiles hK hadj' hl.ge)
  have tie : dual.trace K s = dual.trace M (opposite s) :=
    hdual K (List.mem_toFinset.2 hK) M (List.mem_toFinset.2 hM) s hadj hl
  exact (e2.sub e1).congr (by rw [tie]; ring)

/-! ## Walks through a tiling -/

/-- Walking along a row of unit squares: if leaves containing consecutive squares that meet
across their east and west sides are related, the leaf at the start is related to every leaf met. -/
theorem walk_x {D : ℕ} {L : List Cell} (ht : Tiles D L) (R : Cell → Cell → Prop)
    (hrefl : ∀ A, R A A) (htrans : ∀ A B C, R A B → R B C → R A C) {y a b : ℕ}
    (hy : y < 2 ^ D) (hb : b < 2 ^ D)
    (hstep : ∀ x, a ≤ x → x < b → ∀ A ∈ L, ∀ B ∈ L, Contains D A x y →
      Contains D B (x + 1) y → SideAdj D A .east B → R A B)
    {A₀ : Cell} (hA₀ : A₀ ∈ L) (h₀ : Contains D A₀ a y) :
    ∀ x, a ≤ x → x ≤ b → ∀ B ∈ L, Contains D B x y → R A₀ B := by
  intro x hax
  induction x, hax using Nat.le_induction with
  | base =>
    intro _ B hB hBc
    rw [tiles_unique ht hA₀ hB (by omega) hy h₀ hBc]
    exact hrefl B
  | succ x hax ih =>
    intro hxb B hB hBc
    obtain ⟨A, hA, hAc⟩ := tiles_cover ht (x := x) (y := y) (by omega) hy
    have hRA := ih (by omega) A hA hAc
    by_cases hAB : A = B
    · rw [← hAB]; exact hRA
    · obtain ⟨e1, e2⟩ := tiles_step_x ht hA hB hAB hAc hBc
      have hadj : SideAdj D A .east B := by
        unfold Contains at hAc hBc; simp only [SideAdj]; omega
      exact htrans _ _ _ hRA (hstep x hax (by omega) A hA B hB hAc hBc hadj)

/-- Walking along a column of unit squares. -/
theorem walk_y {D : ℕ} {L : List Cell} (ht : Tiles D L) (R : Cell → Cell → Prop)
    (hrefl : ∀ A, R A A) (htrans : ∀ A B C, R A B → R B C → R A C) {x a b : ℕ}
    (hx : x < 2 ^ D) (hb : b < 2 ^ D)
    (hstep : ∀ y, a ≤ y → y < b → ∀ A ∈ L, ∀ B ∈ L, Contains D A x y →
      Contains D B x (y + 1) → SideAdj D A .north B → R A B)
    {A₀ : Cell} (hA₀ : A₀ ∈ L) (h₀ : Contains D A₀ x a) :
    ∀ y, a ≤ y → y ≤ b → ∀ B ∈ L, Contains D B x y → R A₀ B := by
  intro y hay
  induction y, hay using Nat.le_induction with
  | base =>
    intro _ B hB hBc
    rw [tiles_unique ht hA₀ hB hx (by omega) h₀ hBc]
    exact hrefl B
  | succ y hay ih =>
    intro hyb B hB hBc
    obtain ⟨A, hA, hAc⟩ := tiles_cover ht (x := x) (y := y) hx (by omega)
    have hRA := ih (by omega) A hA hAc
    by_cases hAB : A = B
    · rw [← hAB]; exact hRA
    · obtain ⟨e1, e2⟩ := tiles_step_y ht hA hB hAB hAc hBc
      have hadj : SideAdj D A .north B := by
        unfold Contains at hAc hBc; simp only [SideAdj]; omega
      exact htrans _ _ _ hRA (hstep y hay (by omega) A hA B hB hAc hBc hadj)

theorem contains_corner {D : ℕ} {L : List Cell} (ht : Tiles D L) {K : Cell} (hK : K ∈ L) :
    Contains D K (K.x0 D) (K.y0 D) ∧ K.x0 D < 2 ^ D ∧ K.y0 D < 2 ^ D := by
  have := x0_add_w_le (ht.1 K hK).1 (ht.1 K hK).2.1
  have := y0_add_w_le (ht.1 K hK).1 (ht.1 K hK).2.2
  have := K.w_pos D
  unfold Contains
  omega

/-- The side adjacency graph of a tiling is connected: a relation that is reflexive, symmetric,
transitive and holds across every side adjacency of leaves holds between any two leaves. -/
theorem tiles_connected {D : ℕ} {L : List Cell} (ht : Tiles D L) (R : Cell → Cell → Prop)
    (hrefl : ∀ A, R A A) (hsymm : ∀ A B, R A B → R B A)
    (htrans : ∀ A B C, R A B → R B C → R A C)
    (hadj : ∀ A ∈ L, ∀ B ∈ L, ∀ s, SideAdj D A s B → R A B) :
    ∀ K ∈ L, ∀ M ∈ L, R K M := by
  have h0 : 0 < 2 ^ D := Nat.two_pow_pos D
  obtain ⟨O, hO, hOc⟩ := tiles_cover ht (x := 0) (y := 0) h0 h0
  have hall : ∀ B ∈ L, R O B := by
    intro B hB
    obtain ⟨hBc, hx, hy⟩ := contains_corner ht hB
    obtain ⟨C, hC, hCc⟩ := tiles_cover ht (x := B.x0 D) (y := 0) hx h0
    have r1 := walk_x ht R hrefl htrans (y := 0) (a := 0) (b := B.x0 D) h0 hx
      (fun _ _ _ A hA C hC _ _ h => hadj A hA C hC _ h) hO hOc (B.x0 D) (Nat.zero_le _) le_rfl
      C hC hCc
    have r2 := walk_y ht R hrefl htrans (x := B.x0 D) (a := 0) (b := B.y0 D) hx hy
      (fun _ _ _ A hA C hC _ _ h => hadj A hA C hC _ h) hC hCc (B.y0 D) (Nat.zero_le _) le_rfl
      B hB hBc
    exact htrans _ _ _ r1 r2
  intro K hK M hM
  exact htrans _ _ _ (hsymm _ _ (hall K hK)) (hall M hM)

/-! ## The leaves along one side -/

/-- A leaf containing the unit square just east of `K`, along `K`'s east side, meets that side. -/
theorem sideAdj_east_of_contains {D : ℕ} {L : List Cell} (ht : Tiles D L) {K A : Cell}
    (hK : K ∈ L) (hA : A ∈ L) {y : ℕ} (hy1 : K.y0 D ≤ y) (hy2 : y < K.y0 D + K.w D)
    (hc : Contains D A (K.x0 D + K.w D) y) : SideAdj D K .east A := by
  have := K.w_pos D
  have hne : K ≠ A := by rintro rfl; unfold Contains at hc; omega
  have e := (tiles_step_x ht hK hA hne (x := K.x0 D + K.w D - 1) (y := y)
    (by unfold Contains; omega)
    (by rw [show K.x0 D + K.w D - 1 + 1 = K.x0 D + K.w D by omega]; exact hc)).2
  unfold Contains at hc
  simp only [SideAdj]
  omega

/-- A leaf containing the unit square just west of `K`, along `K`'s west side, meets that side. -/
theorem sideAdj_west_of_contains {D : ℕ} {L : List Cell} (ht : Tiles D L) {K A : Cell}
    (hK : K ∈ L) (hA : A ∈ L) (hx : 0 < K.x0 D) {y : ℕ} (hy1 : K.y0 D ≤ y)
    (hy2 : y < K.y0 D + K.w D) (hc : Contains D A (K.x0 D - 1) y) : SideAdj D K .west A := by
  have := K.w_pos D
  have hne : A ≠ K := by rintro rfl; unfold Contains at hc; omega
  have e := (tiles_step_x ht hA hK hne hc
    (by rw [show K.x0 D - 1 + 1 = K.x0 D by omega]; unfold Contains; omega)).1
  unfold Contains at hc
  simp only [SideAdj]
  omega

/-- A leaf containing the unit square just north of `K`, along `K`'s north side, meets that
side. -/
theorem sideAdj_north_of_contains {D : ℕ} {L : List Cell} (ht : Tiles D L) {K A : Cell}
    (hK : K ∈ L) (hA : A ∈ L) {x : ℕ} (hx1 : K.x0 D ≤ x) (hx2 : x < K.x0 D + K.w D)
    (hc : Contains D A x (K.y0 D + K.w D)) : SideAdj D K .north A := by
  have := K.w_pos D
  have hne : K ≠ A := by rintro rfl; unfold Contains at hc; omega
  have e := (tiles_step_y ht hK hA hne (x := x) (y := K.y0 D + K.w D - 1)
    (by unfold Contains; omega)
    (by rw [show K.y0 D + K.w D - 1 + 1 = K.y0 D + K.w D by omega]; exact hc)).2
  unfold Contains at hc
  simp only [SideAdj]
  omega

/-- A leaf containing the unit square just south of `K`, along `K`'s south side, meets that
side. -/
theorem sideAdj_south_of_contains {D : ℕ} {L : List Cell} (ht : Tiles D L) {K A : Cell}
    (hK : K ∈ L) (hA : A ∈ L) (hy : 0 < K.y0 D) {x : ℕ} (hx1 : K.x0 D ≤ x)
    (hx2 : x < K.x0 D + K.w D) (hc : Contains D A x (K.y0 D - 1)) : SideAdj D K .south A := by
  have := K.w_pos D
  have hne : A ≠ K := by rintro rfl; unfold Contains at hc; omega
  have e := (tiles_step_y ht hA hK hne hc
    (by rw [show K.y0 D - 1 + 1 = K.y0 D by omega]; unfold Contains; omega)).1
  unfold Contains at hc
  simp only [SideAdj]
  omega

/-- The leaves of a tiling meeting one side of a leaf `K` are joined by side adjacencies among
themselves: a relation that is reflexive, symmetric and transitive, and holds between two of them
whenever they share a side, holds between any two of them. -/
theorem side_neighbours_related {D : ℕ} {L : List Cell} (ht : Tiles D L) {K : Cell} (hK : K ∈ L)
    {s : Side} (R : Cell → Cell → Prop) (hrefl : ∀ A, R A A) (hsymm : ∀ A B, R A B → R B A)
    (htrans : ∀ A B C, R A B → R B C → R A C)
    (hstep : ∀ A ∈ L, ∀ B ∈ L, SideAdj D K s A → SideAdj D K s B → ∀ s', SideAdj D A s' B →
      R A B) :
    ∀ F ∈ L, ∀ M ∈ L, SideAdj D K s F → SideAdj D K s M → R F M := by
  intro F hF M hM hKF hKM
  have := x0_add_w_le (ht.1 K hK).1 (ht.1 K hK).2.1
  have := y0_add_w_le (ht.1 K hK).1 (ht.1 K hK).2.2
  have := x0_add_w_le (ht.1 F hF).1 (ht.1 F hF).2.1
  have := y0_add_w_le (ht.1 F hF).1 (ht.1 F hF).2.2
  have := x0_add_w_le (ht.1 M hM).1 (ht.1 M hM).2.1
  have := y0_add_w_le (ht.1 M hM).1 (ht.1 M hM).2.2
  have := K.w_pos D
  have := F.w_pos D
  have := M.w_pos D
  have hstep' := hstep
  cases s
  · simp only [SideAdj] at hKF hKM
    obtain ⟨A₀, hA₀, hA₀c⟩ := tiles_cover ht (x := K.x0 D - 1) (y := K.y0 D) (by omega) (by omega)
    have walk := walk_y ht R hrefl htrans (x := K.x0 D - 1) (a := K.y0 D)
      (b := K.y0 D + K.w D - 1) (by omega) (by omega)
      (fun y hy1 hy2 A hA B hB hAc hBc hAB =>
        hstep' A hA B hB (sideAdj_west_of_contains ht hK hA (by omega) (by omega) (by omega) hAc)
          (sideAdj_west_of_contains ht hK hB (by omega) (by omega) (by omega) hBc) _ hAB)
      hA₀ hA₀c
    have r1 := walk (max (K.y0 D) (F.y0 D)) (by omega) (by omega) F hF
      (by unfold Contains; omega)
    have r2 := walk (max (K.y0 D) (M.y0 D)) (by omega) (by omega) M hM
      (by unfold Contains; omega)
    exact htrans _ _ _ (hsymm _ _ r1) r2
  · simp only [SideAdj] at hKF hKM
    obtain ⟨A₀, hA₀, hA₀c⟩ := tiles_cover ht (x := K.x0 D + K.w D) (y := K.y0 D) (by omega)
      (by omega)
    have walk := walk_y ht R hrefl htrans (x := K.x0 D + K.w D) (a := K.y0 D)
      (b := K.y0 D + K.w D - 1) (by omega) (by omega)
      (fun y hy1 hy2 A hA B hB hAc hBc hAB =>
        hstep' A hA B hB (sideAdj_east_of_contains ht hK hA (by omega) (by omega) hAc)
          (sideAdj_east_of_contains ht hK hB (by omega) (by omega) hBc) _ hAB)
      hA₀ hA₀c
    have r1 := walk (max (K.y0 D) (F.y0 D)) (by omega) (by omega) F hF
      (by unfold Contains; omega)
    have r2 := walk (max (K.y0 D) (M.y0 D)) (by omega) (by omega) M hM
      (by unfold Contains; omega)
    exact htrans _ _ _ (hsymm _ _ r1) r2
  · simp only [SideAdj] at hKF hKM
    obtain ⟨A₀, hA₀, hA₀c⟩ := tiles_cover ht (x := K.x0 D) (y := K.y0 D - 1) (by omega) (by omega)
    have walk := walk_x ht R hrefl htrans (y := K.y0 D - 1) (a := K.x0 D)
      (b := K.x0 D + K.w D - 1) (by omega) (by omega)
      (fun x hx1 hx2 A hA B hB hAc hBc hAB =>
        hstep' A hA B hB (sideAdj_south_of_contains ht hK hA (by omega) (by omega) (by omega) hAc)
          (sideAdj_south_of_contains ht hK hB (by omega) (by omega) (by omega) hBc) _ hAB)
      hA₀ hA₀c
    have r1 := walk (max (K.x0 D) (F.x0 D)) (by omega) (by omega) F hF
      (by unfold Contains; omega)
    have r2 := walk (max (K.x0 D) (M.x0 D)) (by omega) (by omega) M hM
      (by unfold Contains; omega)
    exact htrans _ _ _ (hsymm _ _ r1) r2
  · simp only [SideAdj] at hKF hKM
    obtain ⟨A₀, hA₀, hA₀c⟩ := tiles_cover ht (x := K.x0 D) (y := K.y0 D + K.w D) (by omega)
      (by omega)
    have walk := walk_x ht R hrefl htrans (y := K.y0 D + K.w D) (a := K.x0 D)
      (b := K.x0 D + K.w D - 1) (by omega) (by omega)
      (fun x hx1 hx2 A hA B hB hAc hBc hAB =>
        hstep' A hA B hB (sideAdj_north_of_contains ht hK hA (by omega) (by omega) hAc)
          (sideAdj_north_of_contains ht hK hB (by omega) (by omega) hBc) _ hAB)
      hA₀ hA₀c
    have r1 := walk (max (K.x0 D) (F.x0 D)) (by omega) (by omega) F hF
      (by unfold Contains; omega)
    have r2 := walk (max (K.x0 D) (M.x0 D)) (by omega) (by omega) M hM
      (by unfold Contains; omega)
    exact htrans _ _ _ (hsymm _ _ r1) r2

/-- If every leaf meeting side `s` of `K` has level `K.l + 1`, the potentials of any two of them
differ by an element of `(6 * 2 ^ D * S)⁻¹ ℤ`. -/
theorem fine_neighbours_inLat {D S : ℕ} {L : List Cell} {u q : Field} {dual : Dual}
    (hs : Setting D S L u q dual) (hdual : StrongDual D L dual) {K : Cell} (hK : K ∈ L)
    {s : Side} (hfine : ∀ F ∈ L, SideAdj D K s F → F.l = K.l + 1) :
    ∀ F ∈ L, ∀ M ∈ L, SideAdj D K s F → SideAdj D K s M →
      InLat (6 * 2 ^ D * S) (dual.potential F - dual.potential M) :=
  side_neighbours_related hs.tiles hK
    (fun A B => InLat (6 * 2 ^ D * S) (dual.potential A - dual.potential B))
    (inLat_diff_refl _ _) (fun _ _ => inLat_diff_symm) (fun _ _ _ => inLat_diff_trans)
    (fun A hA B hB hKA hKB _ hAB => equal_level_step hs hdual hA hB hAB
      (by rw [hfine A hA hKA, hfine B hB hKB]))

/-! ## Hanging sides -/

/-- On a balanced tiling, every leaf meeting a side of `K` that meets a strictly finer leaf is one
level finer than `K` and meets that side along half its length. -/
theorem hanging_side {D : ℕ} {L : List Cell} (ht : Tiles D L) (hbal : Balanced D L) {K M : Cell}
    (hK : K ∈ L) (hM : M ∈ L) {s : Side} (hadj : SideAdj D K s M) (hlt : K.l < M.l) :
    ∀ F ∈ L, SideAdj D K s F → F.l = K.l + 1 ∧ (squareIncidence D).ovl K s F = side K / 2 := by
  intro F hF hKF
  have h1 := finer_of_hanging ht hM hF hadj hlt hKF
  have h2 := hbal F hF K hK (adj_symm.1 (adj_of_sideAdj hKF))
  have hFl : F.l = K.l + 1 := by omega
  refine ⟨hFl, ?_⟩
  obtain ⟨c1, c2⟩ := tan_contained (sideAdj_opposite.1 hKF) (by omega)
  rw [tanStart_opposite, tanStart_opposite] at c1 c2
  have hu : overlapUnits D K s F = F.w D := by rw [overlapUnits_eq]; omega
  show (overlapUnits D K s F : ℚ) / 2 ^ D = side K / 2
  rw [hu, ← side_eq_units (ht.1 F hF).1]
  unfold side
  rw [hFl, pow_succ]
  field_simp

/-- On a balanced tiling, `Weak` and `HangingSum` agree for every field. -/
theorem weak_iff_hangingSum_of_tiles {D : ℕ} {L : List Cell} (ht : Tiles D L)
    (hbal : Balanced D L) (u : Field) : Weak D L u ↔ HangingSum D L u := by
  have hcov := covers_of_tiles ht
  have half : ∀ K ∈ L, ∀ M ∈ L, ∀ s, SideAdj D K s M → K.l < M.l →
      (∑ F ∈ L.toFinset, if (squareIncidence D).adj K s F then
        (squareIncidence D).ovl K s F * carried u K s F else 0) =
        side K / 2 * ∑ F ∈ L.toFinset with SideAdj D K s F, u F (opposite s) := by
    intro K hK M hM s ha hlt
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    split_ifs with h1 h2 h2
    · obtain ⟨hl, ho⟩ := hanging_side ht hbal hK hM ha hlt F (List.mem_toFinset.1 hF) h1
      rw [ho, carried, if_neg (by omega)]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · ring
  have own : ∀ K ∈ L, ∀ s, ¬ (squareIncidence D).Boundary L.toFinset K s → ReadOwn D L K s →
      (∑ F ∈ L.toFinset, if (squareIncidence D).adj K s F then
        (squareIncidence D).ovl K s F * carried u K s F else 0) = side K * u K s := by
    intro K hK s hB hr
    have h := traceFlux_of_readOwn hcov hK hr u
    unfold traceFlux at h
    rwa [if_neg hB] at h
  constructor
  · rintro ⟨hl, hw⟩
    refine ⟨fun K hK s hB => ?_, fun K hK M hM s ha hlM =>
      hl K (List.mem_toFinset.1 hK) M (List.mem_toFinset.1 hM) s ha hlM⟩
    have hK' := List.mem_toFinset.1 hK
    by_cases hr : ReadOwn D L K s
    · exact (own K hK' s hB hr).symm
    · simp only [ReadOwn, not_forall, not_le] at hr
      obtain ⟨M, hM, ha, hlt⟩ := hr
      rw [half K hK' M hM s ha hlt, ← hw K hK' s ⟨M, hM, ha, hlt⟩]
      ring
  · rintro ⟨hf, hl⟩
    refine ⟨fun K hK M hM s ha hlM =>
      hl K (List.mem_toFinset.2 hK) M (List.mem_toFinset.2 hM) s ha hlM,
      fun K hK s ⟨M, hM, ha, hlt⟩ => ?_⟩
    have hB : ¬ (squareIncidence D).Boundary L.toFinset K s :=
      fun h => h M (List.mem_toFinset.2 hM) ha
    have e := hf K (List.mem_toFinset.2 hK) s hB
    rw [half K hK M hM s ha hlt] at e
    apply mul_left_cancel₀ (side_pos K).ne'
    linear_combination 2 * e

/-- Across a hanging side of a balanced tiling, the fine potential of a strong dual with zero
residuals differs from the coarse one by an element of `(2 * (6 * 2 ^ D * S))⁻¹ ℤ`. -/
theorem hanging_step {D S : ℕ} {L : List Cell} {u q : Field} {dual : Dual}
    (hs : Setting D S L u q dual) (hbal : Balanced D L) (hdual : StrongDual D L dual)
    {K M : Cell} (hK : K ∈ L) (hM : M ∈ L) {s : Side} (hadj : SideAdj D K s M)
    (hlt : K.l < M.l) :
    InLat (2 * (6 * 2 ^ D * S)) (dual.potential M - dual.potential K) := by
  have ht := hs.tiles
  have hfine : ∀ F ∈ L, SideAdj D K s F → F.l = K.l + 1 := fun F hF hKF =>
    (hanging_side ht hbal hK hM hadj hlt F hF hKF).1
  have hovl : ∀ F ∈ L, SideAdj D K s F → (squareIncidence D).ovl K s F = side K / 2 :=
    fun F hF hKF => (hanging_side ht hbal hK hM hadj hlt F hF hKF).2
  have hb : ¬ (squareIncidence D).Boundary L.toFinset K s :=
    fun h => h M (List.mem_toFinset.2 hM) hadj
  set A := L.toFinset.filter (fun F => SideAdj D K s F) with hA
  have hsum : ∀ g : Cell → ℚ, (∑ F ∈ L.toFinset, if (squareIncidence D).adj K s F then
      (squareIncidence D).ovl K s F * g F else 0) = ∑ F ∈ A, side K / 2 * g F := by
    intro g
    rw [hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun F hF => ?_
    split_ifs with h1 h2 h2
    · rw [hovl F (List.mem_toFinset.1 hF) h1]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  have hcovA : ∑ F ∈ A, side K / 2 = side K := by
    have h1 := hsum (fun _ => 1)
    simp only [mul_one] at h1
    rw [← h1]
    exact (covers_of_tiles ht K (List.mem_toFinset.2 hK) s hb).symm
  have hTF : traceFlux (squareIncidence D) L.toFinset dual.trace K s =
      ∑ F ∈ A, side K / 2 * dual.trace F (opposite s) := by
    rw [← hsum]
    unfold traceFlux
    rw [if_neg hb]
    refine Finset.sum_congr rfl fun F hF => ?_
    split_ifs with h1
    · rw [carried, if_neg (by have := hfine F (List.mem_toFinset.1 hF) h1; omega)]
    · rfl
  have hR := slot_identity (hs.zero K hK s)
  rw [hTF] at hR
  obtain ⟨a, ha⟩ := hs.words K hK s
  obtain ⟨b, hb'⟩ := hs.words K hK (opposite s)
  rw [ha, hb'] at hR
  let g : Cell → ℚ := fun F =>
    (dual.trace F (opposite s) - dual.potential F) + (dual.potential F - dual.potential M)
  have hg : ∀ F ∈ A, InLat (6 * 2 ^ D * S) (g F) := by
    intro F hF
    rw [hA, Finset.mem_filter, List.mem_toFinset] at hF
    exact (readOwn_inLat hs hF.1 (readOwn_of_le ht hK (sideAdj_opposite.1 hF.2)
      (by have := hfine F hF.1 hF.2; omega))).add
      (fine_neighbours_inLat hs hdual hK hfine F hF.1 M hM hF.2 hadj)
  have hsplit : ∑ F ∈ A, side K / 2 * dual.trace F (opposite s) =
      side K / 2 * ∑ F ∈ A, g F + side K * dual.potential M := by
    have e : ∀ F ∈ A, side K / 2 * dual.trace F (opposite s) =
        side K / 2 * g F + side K / 2 * dual.potential M := fun F _ => by simp only [g]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcovA]
  rw [hsplit] at hR
  have key : 2 * (dual.potential M - dual.potential K) =
      2 * (sgn s * (side K * (2 * ((a : ℚ) / S) + (b : ℚ) / S) / 6)) - ∑ F ∈ A, g F := by
    apply mul_left_cancel₀ (side_pos K).ne'
    linear_combination 2 * hR
  apply InLat.half
  rw [key]
  exact (((inLat_sgn_mass (ht.1 K hK).1 a b s).intMul 2).congr (by push_cast; ring)).sub
    (InLat.sum A g hg)

/-! ## Shifted duals -/

theorem traceFlux_shift {D : ℕ} {L : List Cell} (hcov : (squareIncidence D).Covers L.toFinset)
    {K : Cell} (hK : K ∈ L) {s : Side} (t t' : Field) (c : ℚ)
    (hbd : (squareIncidence D).Boundary L.toFinset K s → t' K s = t K s - c)
    (hcar : ∀ M ∈ L, SideAdj D K s M → carried t' K s M = carried t K s M - c) :
    traceFlux (squareIncidence D) L.toFinset t' K s =
      traceFlux (squareIncidence D) L.toFinset t K s - c * side K := by
  unfold traceFlux
  split_ifs with hb
  · rw [hbd hb]; ring
  · rw [hcov K (List.mem_toFinset.2 hK) s hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M hM => ?_
    split_ifs with ha
    · rw [hcar M (List.mem_toFinset.1 hM) ha]; ring
    · simp

theorem gap_eq_of_shift {D : ℕ} {L : List Cell} {u q : Field} {dual dual' : Dual} (c : ℚ)
    (hp : ∀ K ∈ L, dual'.potential K = dual.potential K - c)
    (htf : ∀ K ∈ L, ∀ s, traceFlux (squareIncidence D) L.toFinset dual'.trace K s =
      traceFlux (squareIncidence D) L.toFinset dual.trace K s - c * side K) :
    gap D L u q dual' = gap D L u q dual := by
  unfold gap
  congr 1
  apply List.map_congr_left
  intro K hK
  have hr : DualGap.residual D L u q dual' K = DualGap.residual D L u q dual K := by
    funext s
    unfold DualGap.residual dualSlot
    rw [hp K hK, htf K hK s]
    ring
  unfold leafGap
  rw [hr]

theorem two_mul_scale (D S : ℕ) : (2 : ℚ) * (6 * 2 ^ D * S) = 6 * 2 ^ (D + 1) * S := by
  rw [pow_succ]; ring

/-! ## The strong class -/

/-- Strong class on a balanced tiling. Let the mismatch `u - q` lie in `S⁻¹ ℤ` on every slot of a
leaf and let a strong dual have gap zero at `u` and `q`. Then shifting all its potentials and
traces by one constant `c` and setting to zero the traces on the slots that `traceFlux` never
reads (those failing `ReadOwn`) gives a strong dual with gap zero whose potentials and traces on
the leaves lie in `(6 * 2 ^ (D + 1) * S)⁻¹ ℤ`. -/
theorem strong_dual_scale {D S : ℕ} {L : List Cell} (ht : Tiles D L) (hbal : Balanced D L)
    {u q : Field} (hw : ∀ K ∈ L, ∀ s, ∃ z : ℤ, u K s - q K s = z / S) {dual : Dual}
    (hdual : StrongDual D L dual) (hgap : gap D L u q dual = 0) :
    ∃ dual' : Dual, StrongDual D L dual' ∧ gap D L u q dual' = 0 ∧
      (∃ c : ℚ, ∀ K ∈ L, dual'.potential K = dual.potential K - c ∧
        ∀ s, dual'.trace K s = if ReadOwn D L K s then dual.trace K s - c else 0) ∧
      ∀ K ∈ L, (∃ z : ℤ, dual'.potential K = z / (6 * 2 ^ (D + 1) * S)) ∧
        ∀ s, ∃ z : ℤ, dual'.trace K s = z / (6 * 2 ^ (D + 1) * S) := by
  have hs : Setting D S L u q dual := ⟨ht, hw, fun K hK s => residual_eq_zero hgap hK s⟩
  obtain ⟨O, hO, -⟩ := tiles_cover ht (x := 0) (y := 0) (Nat.two_pow_pos D) (Nat.two_pow_pos D)
  have hconn : ∀ K ∈ L, ∀ M ∈ L,
      InLat (2 * (6 * 2 ^ D * S)) (dual.potential K - dual.potential M) := by
    refine tiles_connected ht _ (inLat_diff_refl _ _) (fun _ _ => inLat_diff_symm)
      (fun _ _ _ => inLat_diff_trans) ?_
    intro A hA B hB s hAB
    rcases lt_trichotomy A.l B.l with h | h | h
    · exact inLat_diff_symm (hanging_step hs hbal hdual hA hB hAB h)
    · exact (equal_level_step hs hdual hA hB hAB h.symm).two_mul
    · exact hanging_step hs hbal hdual hB hA (sideAdj_opposite.1 hAB) h
  let c := dual.potential O
  let dual' : Dual := ⟨fun K => dual.potential K - c,
    fun K s => if ReadOwn D L K s then dual.trace K s - c else 0⟩
  refine ⟨dual', ?_, ?_, ⟨c, fun K _ => ⟨rfl, fun s => rfl⟩⟩, fun K hK => ⟨?_, fun s => ?_⟩⟩
  · intro K hK M hM s hadj hl
    have hK' := List.mem_toFinset.1 hK
    have hM' := List.mem_toFinset.1 hM
    show (if ReadOwn D L K s then dual.trace K s - c else 0) =
      (if ReadOwn D L M (opposite s) then dual.trace M (opposite s) - c else 0)
    rw [if_pos (readOwn_of_le ht hM' hadj hl.le),
      if_pos (readOwn_of_le ht hK' (sideAdj_opposite.1 hadj) hl.ge), hdual K hK M hM s hadj hl]
  · rw [gap_eq_of_shift c (fun K _ => rfl) ?_, hgap]
    intro K hK s
    refine traceFlux_shift (covers_of_tiles ht) hK dual.trace dual'.trace c ?_ ?_
    · intro hb
      show (if ReadOwn D L K s then dual.trace K s - c else 0) = _
      rw [if_pos (show ReadOwn D L K s from
        fun M hM h => absurd h (hb M (List.mem_toFinset.2 hM)))]
    · intro M hM hadj
      unfold carried
      split_ifs with hle
      · show (if ReadOwn D L K s then dual.trace K s - c else 0) = _
        rw [if_pos (readOwn_of_le ht hM hadj hle)]
      · show (if ReadOwn D L M (opposite s) then dual.trace M (opposite s) - c else 0) = _
        rw [if_pos (readOwn_of_le ht hK (sideAdj_opposite.1 hadj) (by omega))]
  · have h := hconn K hK O hO
    rw [two_mul_scale] at h
    exact h
  · show ∃ z : ℤ, (if ReadOwn D L K s then dual.trace K s - c else 0) = z / _
    split_ifs with hr
    · have h := ((readOwn_inLat hs hK hr).two_mul.add (hconn K hK O hO)).congr
        (show _ = dual.trace K s - c by ring)
      rw [two_mul_scale] at h
      exact h
    · exact ⟨0, by simp⟩

/-! ## The hanging-sum class -/

/-- For traces equal across every adjacency and overlap lengths summing to the side, the
integrated trace of every slot of a leaf is `side K` times its trace. -/
theorem traceFlux_of_strong_trace {D : ℕ} {L : List Cell}
    (hcov : (squareIncidence D).Covers L.toFinset) {t : Field} (htr : Strong D L t) {K : Cell}
    (hK : K ∈ L) (s : Side) :
    traceFlux (squareIncidence D) L.toFinset t K s = side K * t K s := by
  unfold traceFlux
  split_ifs with hb
  · rfl
  · rw [hcov K (List.mem_toFinset.2 hK) s hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM => ?_
    split_ifs with ha
    · unfold carried
      split_ifs
      · rfl
      · rw [htr K hK M (List.mem_toFinset.1 hM) s ha]
    · simp

/-- Hanging-sum class on every tiling, balanced or not. Let the mismatch `u - q` lie in `S⁻¹ ℤ`
on every slot of a leaf and let a hanging-sum dual have gap zero at `u` and `q`. Then shifting all
its potentials and traces by one constant `c` gives a hanging-sum dual with gap zero whose
potentials and traces on the leaves lie in `(6 * 2 ^ D * S)⁻¹ ℤ`. -/
theorem hangingSum_dual_scale {D S : ℕ} {L : List Cell} (ht : Tiles D L) {u q : Field}
    (hw : ∀ K ∈ L, ∀ s, ∃ z : ℤ, u K s - q K s = z / S) {dual : Dual}
    (hdual : HangingSumDual D L dual) (hgap : gap D L u q dual = 0) :
    ∃ dual' : Dual, HangingSumDual D L dual' ∧ gap D L u q dual' = 0 ∧
      (∃ c : ℚ, ∀ K ∈ L, dual'.potential K = dual.potential K - c ∧
        ∀ s, dual'.trace K s = dual.trace K s - c) ∧
      ∀ K ∈ L, (∃ z : ℤ, dual'.potential K = z / (6 * 2 ^ D * S)) ∧
        ∀ s, ∃ z : ℤ, dual'.trace K s = z / (6 * 2 ^ D * S) := by
  have hs : Setting D S L u q dual := ⟨ht, hw, fun K hK s => residual_eq_zero hgap hK s⟩
  have hcov := covers_of_tiles ht
  have hown : ∀ K ∈ L, ∀ s, InLat (6 * 2 ^ D * S) (dual.trace K s - dual.potential K) :=
    fun K hK s => inLat_of_traceFlux hs hK (traceFlux_of_strong_trace hcov hdual hK s)
  obtain ⟨O, hO, -⟩ := tiles_cover ht (x := 0) (y := 0) (Nat.two_pow_pos D) (Nat.two_pow_pos D)
  have hconn : ∀ K ∈ L, ∀ M ∈ L,
      InLat (6 * 2 ^ D * S) (dual.potential K - dual.potential M) := by
    refine tiles_connected ht _ (inLat_diff_refl _ _) (fun _ _ => inLat_diff_symm)
      (fun _ _ _ => inLat_diff_trans) ?_
    intro A hA B hB s hAB
    exact ((hown B hB (opposite s)).sub (hown A hA s)).congr
      (by rw [hdual A hA B hB s hAB]; ring)
  let c := dual.potential O
  let dual' : Dual := ⟨fun K => dual.potential K - c, fun K s => dual.trace K s - c⟩
  refine ⟨dual', ?_, ?_, ⟨c, fun K _ => ⟨rfl, fun s => rfl⟩⟩, fun K hK => ⟨?_, fun s => ?_⟩⟩
  · intro K hK M hM s hadj
    show dual.trace K s - c = dual.trace M (opposite s) - c
    rw [hdual K hK M hM s hadj]
  · rw [gap_eq_of_shift c (fun K _ => rfl) ?_, hgap]
    intro K hK s
    refine traceFlux_shift hcov hK dual.trace dual'.trace c (fun _ => rfl) ?_
    intro M _ _
    unfold carried
    split_ifs <;> rfl
  · exact hconn K hK O hO
  · exact ((hown K hK s).add (hconn K hK O hO)).congr (by ring)

/-! ## Primes of the denominators -/

theorem den_dvd_of_inLat {N : ℕ} {x : ℚ} (hx : ∃ z : ℤ, x = z / N) : x.den ∣ N := by
  obtain ⟨z, rfl⟩ := hx
  have h := Rat.den_dvd z N
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  exact_mod_cast h

/-- A prime dividing the denominator of an element of `(6 * 2 ^ n * S)⁻¹ ℤ` is `2`, `3` or a
prime of `S`. -/
theorem prime_of_scale {n S : ℕ} {x : ℚ} (hx : ∃ z : ℤ, x = z / (6 * 2 ^ n * S)) {p : ℕ}
    (hp : p.Prime) (hpx : p ∣ x.den) : p = 2 ∨ p = 3 ∨ p ∣ S := by
  have hx' : ∃ z : ℤ, x = z / ((6 * 2 ^ n * S : ℕ) : ℚ) := by
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, by push_cast; exact hz⟩
  have hd := hpx.trans (den_dvd_of_inLat hx')
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have h6 : p ∣ 2 * 3 := h
      rcases (Nat.Prime.dvd_mul hp).1 h6 with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h))
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  · exact Or.inr (Or.inr h)

/-- Corollary of `strong_dual_scale`: under its hypotheses some strong dual with gap zero has no
prime but `2`, `3` and the primes of `S` in the denominator of a potential or trace of a leaf. -/
theorem strong_dual_primes {D S : ℕ} {L : List Cell} (ht : Tiles D L) (hbal : Balanced D L)
    {u q : Field} (hw : ∀ K ∈ L, ∀ s, ∃ z : ℤ, u K s - q K s = z / S) {dual : Dual}
    (hdual : StrongDual D L dual) (hgap : gap D L u q dual = 0) :
    ∃ dual' : Dual, StrongDual D L dual' ∧ gap D L u q dual' = 0 ∧
      ∀ K ∈ L, ∀ p : ℕ, p.Prime →
        (p ∣ (dual'.potential K).den ∨ ∃ s, p ∣ (dual'.trace K s).den) →
          p = 2 ∨ p = 3 ∨ p ∣ S := by
  obtain ⟨dual', h1, h2, -, h4⟩ := strong_dual_scale ht hbal hw hdual hgap
  refine ⟨dual', h1, h2, fun K hK p hp hpd => ?_⟩
  rcases hpd with h | ⟨s, h⟩
  · exact prime_of_scale (h4 K hK).1 hp h
  · exact prime_of_scale ((h4 K hK).2 s) hp h

/-- Corollary of `hangingSum_dual_scale`: under its hypotheses some hanging-sum dual with gap zero
has no prime but `2`, `3` and the primes of `S` in the denominator of a potential or trace of a
leaf. -/
theorem hangingSum_dual_primes {D S : ℕ} {L : List Cell} (ht : Tiles D L) {u q : Field}
    (hw : ∀ K ∈ L, ∀ s, ∃ z : ℤ, u K s - q K s = z / S) {dual : Dual}
    (hdual : HangingSumDual D L dual) (hgap : gap D L u q dual = 0) :
    ∃ dual' : Dual, HangingSumDual D L dual' ∧ gap D L u q dual' = 0 ∧
      ∀ K ∈ L, ∀ p : ℕ, p.Prime →
        (p ∣ (dual'.potential K).den ∨ ∃ s, p ∣ (dual'.trace K s).den) →
          p = 2 ∨ p = 3 ∨ p ∣ S := by
  obtain ⟨dual', h1, h2, -, h4⟩ := hangingSum_dual_scale ht hw hdual hgap
  refine ⟨dual', h1, h2, fun K hK p hp hpd => ?_⟩
  rcases hpd with h | ⟨s, h⟩
  · exact prime_of_scale (h4 K hK).1 hp h
  · exact prime_of_scale ((h4 K hK).2 s) hp h

end Navier.HangingFaceFlux.Quadtree.DualScale
