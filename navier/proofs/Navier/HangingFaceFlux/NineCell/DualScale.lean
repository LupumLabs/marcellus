import Navier.HangingFaceFlux.Quadtree.DualScale
import Navier.HangingFaceFlux.NineCell.Cover
import Navier.HangingFaceFlux.NineCell.DualGapClasses

/-! Integral zero-gap duals of the octree dual gap `NineCell.Octree.DualGap`, the
three-dimensional lift of `Quadtree.DualScale`. A candidate `u` and a target `q` have their
mismatch in `S⁻¹ ℤ` on every slot of a tiling `L` of depth `D`, and some dual of the class has gap
zero at `u` and `q`. On every slot read by its own trace the zero residual is (R), `slot_identity`:
`traceFlux - side K ^ 2 * potential K = sgn f * massSlot`, and then trace minus potential lies in
`(6 * 2 ^ D * S)⁻¹ ℤ`.

* `covers_of_tiles`: a tiling gives the area identity `Incidence.Covers` of `cubeIncidence D`.
* Hanging-sum class (`hangingSum_dual_scale`): on every tiling, with no balance hypothesis, a
  common shift of the given dual is a hanging-sum dual with gap zero whose potentials and traces
  on the leaves lie in `(6 * 2 ^ D * S)⁻¹ ℤ`.
* Strong class (`strong_dual_scale`): on a tiling with `Balanced D 2` (face balance; edge and
  vertex contacts are unconstrained), a common shift of the given dual, with the slots that
  `traceFlux` never reads set to zero, is a strong dual with gap zero whose potentials and traces
  on the leaves lie in `(6 * 2 ^ (D + 2) * S)⁻¹ ℤ`. Across a hanging face (R) averages the traces
  of the four fine leaves, which are joined by equal-level faces (`face_neighbours_related`).
* `strong_dual_primes`, `hangingSum_dual_primes`: no prime but `2`, `3` and the primes of `S`
  divides the denominator of a potential or trace of these duals on a leaf.
* `quarterFaces_of_tiles`, `weak_iff_hangingSum_of_tiles`: a tiling with face balance has
  `QuarterFaces`, so `Weak` and `HangingSum` agree on it (`weak_iff_hangingSum`). -/

namespace Navier.HangingFaceFlux.NineCell.Octree.DualScale

open Cube DualGap
open Quadtree.DualScale (InLat inLat_zero inLat_diff_refl inLat_diff_symm inLat_diff_trans
  inLat_level prime_of_scale)

/-! ## Points of a tiling -/

/-- The unit cube with lower corner `p` lies in `c`. -/
def InCube (D : ℕ) (c : Cube) (p : Fin 3 → ℕ) : Prop :=
  ∀ t, c.pos D t ≤ p t ∧ p t < c.pos D t + c.w D

theorem inCube_iff {D : ℕ} {c : Cube} {p : Fin 3 → ℕ} :
    InCube D c p ↔ Contains D c (p 0) (p 1) (p 2) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ t
    fin_cases t
    · exact h0
    · exact h1
    · exact h2

theorem w_pos (D : ℕ) (c : Cube) : 0 < c.w D := Nat.two_pow_pos _

theorem idx_lt {D : ℕ} {L : List Cube} (ht : Tiles D L) {c : Cube} (hc : c ∈ L) (t : Fin 3) :
    c.idx t < 2 ^ c.l := by
  obtain ⟨-, hi, hj, hk⟩ := ht.1 c hc
  fin_cases t
  · exact hi
  · exact hj
  · exact hk

theorem pos_add_w_le {D : ℕ} {L : List Cube} (ht : Tiles D L) {c : Cube} (hc : c ∈ L)
    (t : Fin 3) : c.pos D t + c.w D ≤ 2 ^ D := by
  have hl := (ht.1 c hc).1
  have hi := idx_lt ht hc t
  unfold Cube.pos Cube.w
  calc c.idx t * 2 ^ (D - c.l) + 2 ^ (D - c.l) = (c.idx t + 1) * 2 ^ (D - c.l) := by ring
    _ ≤ 2 ^ c.l * 2 ^ (D - c.l) := Nat.mul_le_mul_right _ hi
    _ = 2 ^ D := by rw [← pow_add]; congr 1; omega

theorem tiles_unique {D : ℕ} {L : List Cube} (ht : Tiles D L) {Q Q' : Cube} (hQ : Q ∈ L)
    (hQ' : Q' ∈ L) {p : Fin 3 → ℕ} (hp : ∀ t, p t < 2 ^ D) (h : InCube D Q p)
    (h' : InCube D Q' p) : Q = Q' := by
  obtain ⟨X, hX⟩ := List.length_eq_one_iff.1 (ht.2 (p 0) (hp 0) (p 1) (hp 1) (p 2) (hp 2))
  have m1 : Q ∈ L.filter fun c => decide (Contains D c (p 0) (p 1) (p 2)) :=
    List.mem_filter.2 ⟨hQ, by simpa using inCube_iff.1 h⟩
  have m2 : Q' ∈ L.filter fun c => decide (Contains D c (p 0) (p 1) (p 2)) :=
    List.mem_filter.2 ⟨hQ', by simpa using inCube_iff.1 h'⟩
  rw [hX] at m1 m2
  simp only [List.mem_singleton] at m1 m2
  rw [m1, m2]

theorem tiles_cover {D : ℕ} {L : List Cube} (ht : Tiles D L) {p : Fin 3 → ℕ}
    (hp : ∀ t, p t < 2 ^ D) : ∃ Q ∈ L, InCube D Q p := by
  obtain ⟨X, hX⟩ := List.length_eq_one_iff.1 (ht.2 (p 0) (hp 0) (p 1) (hp 1) (p 2) (hp 2))
  have : X ∈ L.filter fun c => decide (Contains D c (p 0) (p 1) (p 2)) := by rw [hX]; simp
  obtain ⟨h1, h2⟩ := List.mem_filter.1 this
  exact ⟨X, h1, inCube_iff.2 (by simpa using h2)⟩

/-- Two leaves of a tiling whose open projections overlap on every axis are equal. -/
theorem tiles_separated {D : ℕ} {L : List Cube} (ht : Tiles D L) {K M : Cube} (hK : K ∈ L)
    (hM : M ∈ L)
    (ho : ∀ s, K.pos D s < M.pos D s + M.w D ∧ M.pos D s < K.pos D s + K.w D) : K = M := by
  have := w_pos D K
  have := w_pos D M
  refine tiles_unique ht hK hM (p := fun s => max (K.pos D s) (M.pos D s)) (fun s => ?_)
    (fun s => ?_) (fun s => ?_)
  · have := pos_add_w_le ht hK s
    have := ho s
    omega
  · have := ho s
    simp only
    constructor <;> omega
  · have := ho s
    simp only
    constructor <;> omega

/-- Of two distinct leaves containing the unit cubes `p` and `p + e_t`, the first ends and the
second starts at `p t + 1`. -/
theorem tiles_step {D : ℕ} {L : List Cube} (ht : Tiles D L) {A B : Cube} (hA : A ∈ L)
    (hB : B ∈ L) (hne : A ≠ B) {p : Fin 3 → ℕ} {t : Fin 3} (hAp : InCube D A p)
    (hBp : InCube D B (Function.update p t (p t + 1))) :
    A.pos D t + A.w D = p t + 1 ∧ B.pos D t = p t + 1 := by
  have hpB : ∀ s, Function.update p t (p t + 1) s < 2 ^ D := fun s =>
    lt_of_lt_of_le (hBp s).2 (pos_add_w_le ht hB s)
  have hp : ∀ s, p s < 2 ^ D := fun s => lt_of_lt_of_le (hAp s).2 (pos_add_w_le ht hA s)
  have hBt := hBp t
  rw [Function.update_self] at hBt
  have hAt := hAp t
  constructor
  · by_contra h
    apply hne
    refine tiles_unique ht hA hB hpB (fun s => ?_) hBp
    by_cases hs : s = t
    · subst hs; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hs]; exact hAp s
  · by_contra h
    apply hne
    refine tiles_unique ht hA hB hp hAp (fun s => ?_)
    by_cases hs : s = t
    · subst hs; omega
    · have := hBp s
      rw [Function.update_of_ne hs] at this
      exact this

/-! ## Face adjacency in coordinates -/

theorem faceAdj_mk {D : ℕ} {K M : Cube} {f : Fin 6}
    (hn : if bit f = 1 then K.pos D (axis f) + K.w D = M.pos D (axis f)
      else M.pos D (axis f) + M.w D = K.pos D (axis f))
    (ho : ∀ s, s ≠ axis f → K.pos D s < M.pos D s + M.w D ∧ M.pos D s < K.pos D s + K.w D) :
    FaceAdj D K f M := by
  have hK := w_pos D K
  have hM := w_pos D M
  have hopen : ∀ s, s ≠ axis f → AxisOpen D K M s := fun s hs =>
    ⟨hK, hM, (ho s hs).1, (ho s hs).2⟩
  refine ⟨hn, ?_, ?_, ?_⟩
  · by_cases h : axis f = 0
    · exact Or.inl h
    · exact Or.inr (hopen 0 (Ne.symm h))
  · by_cases h : axis f = 1
    · exact Or.inl h
    · exact Or.inr (hopen 1 (Ne.symm h))
  · by_cases h : axis f = 2
    · exact Or.inl h
    · exact Or.inr (hopen 2 (Ne.symm h))

theorem faceAdj_open {D : ℕ} {K M : Cube} {f : Fin 6} (h : FaceAdj D K f M) (s : Fin 3)
    (hs : s ≠ axis f) : K.pos D s < M.pos D s + M.w D ∧ M.pos D s < K.pos D s + K.w D := by
  obtain ⟨-, h0, h1, h2⟩ := h
  have key : AxisOpen D K M s := by
    fin_cases s
    · exact h0.resolve_left (fun e => hs e.symm)
    · exact h1.resolve_left (fun e => hs e.symm)
    · exact h2.resolve_left (fun e => hs e.symm)
  exact ⟨key.2.2.1, key.2.2.2⟩

theorem faceAdj_normal {D : ℕ} {K M : Cube} {f : Fin 6} (h : FaceAdj D K f M) :
    if bit f = 1 then K.pos D (axis f) + K.w D = M.pos D (axis f)
      else M.pos D (axis f) + M.w D = K.pos D (axis f) := h.1

theorem tan1_ne (t : Fin 3) : tan1 t ≠ t := by fin_cases t <;> decide
theorem tan2_ne (t : Fin 3) : tan2 t ≠ t := by fin_cases t <;> decide
theorem tan2_ne_tan1 (t : Fin 3) : tan2 t ≠ tan1 t := by fin_cases t <;> decide

theorem axes_cover (t s : Fin 3) : s = t ∨ s = tan1 t ∨ s = tan2 t := by
  fin_cases t <;> fin_cases s <;> decide

theorem fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp

theorem bit_cases (f : Fin 6) : bit f = 0 ∨ bit f = 1 := by fin_cases f <;> decide

theorem sgn_cases (f : Fin 6) : sgn f = 1 ∨ sgn f = -1 := by fin_cases f <;> norm_num [sgn]

theorem sgn_mul_self (f : Fin 6) : sgn f * sgn f = 1 := by fin_cases f <;> norm_num [sgn]

/-! ## Walks through a tiling -/

/-- Walking along a line of unit cubes parallel to axis `t`. -/
theorem walk_line {D : ℕ} {L : List Cube} (ht : Tiles D L) (R : Cube → Cube → Prop)
    (hrefl : ∀ A, R A A) (htrans : ∀ A B C, R A B → R B C → R A C) (p : Fin 3 → ℕ) (t : Fin 3)
    {a b : ℕ} (hp : ∀ s, s ≠ t → p s < 2 ^ D) (hb : b < 2 ^ D)
    (hstep : ∀ k, a ≤ k → k < b → ∀ A ∈ L, ∀ B ∈ L, InCube D A (Function.update p t k) →
      InCube D B (Function.update p t (k + 1)) → FaceAdj D A (faceIx t 1) B → R A B)
    {A₀ : Cube} (hA₀ : A₀ ∈ L) (h₀ : InCube D A₀ (Function.update p t a)) :
    ∀ k, a ≤ k → k ≤ b → ∀ B ∈ L, InCube D B (Function.update p t k) → R A₀ B := by
  have hbd : ∀ k, k ≤ b → ∀ s, Function.update p t k s < 2 ^ D := by
    intro k hk s
    by_cases hs : s = t
    · subst hs; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hs]; exact hp s hs
  intro k hak
  induction k, hak using Nat.le_induction with
  | base =>
    intro hab B hB hBc
    rw [tiles_unique ht hA₀ hB (hbd a hab) h₀ hBc]
    exact hrefl B
  | succ k hak ih =>
    intro hkb B hB hBc
    obtain ⟨A, hA, hAc⟩ := tiles_cover ht (hbd k (by omega))
    have hRA := ih (by omega) A hA hAc
    by_cases hAB : A = B
    · rw [← hAB]; exact hRA
    · have hupd : Function.update (Function.update p t k) t (Function.update p t k t + 1) =
          Function.update p t (k + 1) := by
        rw [Function.update_idem, Function.update_self]
      have hBc' : InCube D B
          (Function.update (Function.update p t k) t (Function.update p t k t + 1)) := by
        rw [hupd]; exact hBc
      obtain ⟨e1, e2⟩ := tiles_step ht hA hB hAB hAc hBc'
      rw [Function.update_self] at e1 e2
      have hadj : FaceAdj D A (faceIx t 1) B := by
        apply faceAdj_mk
        · rw [bit_faceIx, axis_faceIx, if_pos rfl]; omega
        · intro s hs
          rw [axis_faceIx] at hs
          have h1 := hAc s
          have h2 := hBc s
          rw [Function.update_of_ne hs] at h1 h2
          constructor <;> omega
      exact htrans _ _ _ hRA (hstep k hak (by omega) A hA B hB hAc hBc hadj)

/-- The face adjacency graph of a tiling is connected: a relation that is reflexive, symmetric,
transitive and holds across every face adjacency of leaves holds between any two leaves. -/
theorem tiles_connected {D : ℕ} {L : List Cube} (ht : Tiles D L) (R : Cube → Cube → Prop)
    (hrefl : ∀ A, R A A) (hsymm : ∀ A B, R A B → R B A)
    (htrans : ∀ A B C, R A B → R B C → R A C)
    (hadj : ∀ A ∈ L, ∀ B ∈ L, ∀ f, FaceAdj D A f B → R A B) :
    ∀ K ∈ L, ∀ M ∈ L, R K M := by
  have h0 : (0 : ℕ) < 2 ^ D := Nat.two_pow_pos D
  have hstep : ∀ (p : Fin 3 → ℕ) (t : Fin 3) (b : ℕ), ∀ k, 0 ≤ k → k < b → ∀ A ∈ L, ∀ B ∈ L,
      InCube D A (Function.update p t k) → InCube D B (Function.update p t (k + 1)) →
        FaceAdj D A (faceIx t 1) B → R A B :=
    fun _ _ _ _ _ _ A hA B hB _ _ h => hadj A hA B hB _ h
  let z : Fin 3 → ℕ := fun _ => 0
  obtain ⟨O, hO, hOc⟩ := tiles_cover ht (p := z) (fun _ => h0)
  have hall : ∀ B ∈ L, R O B := by
    intro B hB
    let c : Fin 3 → ℕ := fun s => B.pos D s
    have hc : ∀ s, c s < 2 ^ D := fun s =>
      lt_of_lt_of_le (Nat.lt_add_of_pos_right (w_pos D B)) (pos_add_w_le ht hB s)
    have hBc : InCube D B c := fun s => ⟨le_rfl, Nat.lt_add_of_pos_right (w_pos D B)⟩
    let q1 := Function.update z 0 (c 0)
    let q2 := Function.update q1 1 (c 1)
    have hq1 : ∀ s, q1 s < 2 ^ D := by
      intro s
      by_cases hs : s = 0
      · subst hs; simp only [q1, Function.update_self]; exact hc 0
      · simp only [q1, Function.update_of_ne hs]; exact h0
    have hq2 : ∀ s, q2 s < 2 ^ D := by
      intro s
      by_cases hs : s = 1
      · subst hs; simp only [q2, Function.update_self]; exact hc 1
      · simp only [q2, Function.update_of_ne hs]; exact hq1 s
    have e0 : Function.update z 0 0 = z := Function.update_eq_self 0 z
    have e1 : Function.update q1 1 0 = q1 := Function.update_eq_self 1 q1
    have e2 : Function.update q2 2 0 = q2 := Function.update_eq_self 2 q2
    have ec : Function.update q2 2 (c 2) = c := by
      funext s
      fin_cases s <;> simp [q2, q1, c, z]
    obtain ⟨C1, hC1, hC1c⟩ := tiles_cover ht hq1
    obtain ⟨C2, hC2, hC2c⟩ := tiles_cover ht hq2
    have r1 := walk_line ht R hrefl htrans z 0 (a := 0) (b := c 0) (fun _ _ => h0) (hc 0)
      (hstep z 0 (c 0)) hO (by rw [e0]; exact hOc) (c 0) (Nat.zero_le _) le_rfl C1 hC1 hC1c
    have r2 := walk_line ht R hrefl htrans q1 1 (a := 0) (b := c 1) (fun s _ => hq1 s) (hc 1)
      (hstep q1 1 (c 1)) hC1 (by rw [e1]; exact hC1c) (c 1) (Nat.zero_le _) le_rfl C2 hC2 hC2c
    have r3 := walk_line ht R hrefl htrans q2 2 (a := 0) (b := c 2) (fun s _ => hq2 s) (hc 2)
      (hstep q2 2 (c 2)) hC2 (by rw [e2]; exact hC2c) (c 2) (Nat.zero_le _) le_rfl B hB
      (by rw [ec]; exact hBc)
    exact htrans _ _ _ (htrans _ _ _ r1 r2) r3
  intro K hK M hM
  exact htrans _ _ _ (hsymm _ _ (hall K hK)) (hall M hM)

/-! ## Geometry of a tiling -/

theorem w_dvd {D : ℕ} {Q c : Cube} (h : c.l ≤ Q.l) : Q.w D ∣ c.w D := pow_dvd_pow 2 (by omega)

theorem w_dvd_pos {D : ℕ} {Q c : Cube} (h : c.l ≤ Q.l) (s : Fin 3) : Q.w D ∣ c.pos D s :=
  Dvd.dvd.mul_left (w_dvd h) _

/-- If face `f` of `K` meets `M` and `M` is not finer, the face of `K` lies in that of `M` along
both tangential axes. -/
theorem tan_contained {D : ℕ} {K M : Cube} {f : Fin 6} (h : FaceAdj D K f M) (hle : M.l ≤ K.l)
    (s : Fin 3) (hs : s ≠ axis f) :
    M.pos D s ≤ K.pos D s ∧ K.pos D s + K.w D ≤ M.pos D s + M.w D := by
  obtain ⟨h1, h2⟩ := faceAdj_open h s hs
  have d1 := w_dvd (D := D) (Q := K) (c := M) hle
  have dM := w_dvd_pos (D := D) (Q := K) (c := M) hle s
  have dK := w_dvd_pos (D := D) (Q := K) (c := K) le_rfl s
  exact ⟨by by_contra hc; have := Quadtree.aligned_le dK dM (by omega); omega,
    Quadtree.aligned_le dK (Nat.dvd_add dM d1) h1⟩

/-- In a tiling, a face of `K` that meets a leaf `M` of level at most `K.l` meets no other leaf. -/
theorem faceAdj_unique {D : ℕ} {L : List Cube} (ht : Tiles D L) {K M N : Cube} (hM : M ∈ L)
    (hN : N ∈ L) {f : Fin 6} (hKM : FaceAdj D K f M) (hle : M.l ≤ K.l)
    (hKN : FaceAdj D K f N) : N = M := by
  apply tiles_separated ht hN hM
  intro s
  have := w_pos D N
  have := w_pos D M
  have := w_pos D K
  by_cases hs : s = axis f
  · rw [hs]
    have h1 := faceAdj_normal hKM
    have h2 := faceAdj_normal hKN
    split_ifs at h1 h2 <;> constructor <;> omega
  · obtain ⟨c1, c2⟩ := tan_contained hKM hle s hs
    obtain ⟨n1, n2⟩ := faceAdj_open hKN s hs
    constructor <;> omega

/-- Every leaf of `L` meeting face `f` of `K` has level at most `K.l`. Then `traceFlux` reads the
trace of `K` on that slot (`traceFlux_of_readOwn`). On a tiling, a slot failing it meets only
strictly finer leaves (`finer_of_hanging`), whose traces `traceFlux` reads instead. -/
def ReadOwn (D : ℕ) (L : List Cube) (K : Cube) (f : Fin 6) : Prop :=
  ∀ M ∈ L, FaceAdj D K f M → M.l ≤ K.l

instance (D : ℕ) (L : List Cube) (K : Cube) (f : Fin 6) : Decidable (ReadOwn D L K f) := by
  unfold ReadOwn; infer_instance

theorem readOwn_of_le {D : ℕ} {L : List Cube} (ht : Tiles D L) {K M : Cube} (hM : M ∈ L)
    {f : Fin 6} (hKM : FaceAdj D K f M) (hle : M.l ≤ K.l) : ReadOwn D L K f := by
  intro N hN hKN
  rw [faceAdj_unique ht hM hN hKM hle hKN]
  exact hle

theorem finer_of_hanging {D : ℕ} {L : List Cube} (ht : Tiles D L) {K M N : Cube} (hM : M ∈ L)
    (hN : N ∈ L) {f : Fin 6} (hKM : FaceAdj D K f M) (hlt : K.l < M.l)
    (hKN : FaceAdj D K f N) : K.l < N.l := by
  by_contra h
  have := faceAdj_unique ht hN hM hKN (by omega) hKM
  subst this
  omega

/-- A leaf containing the unit cube just across face `f` of `K`, within that face, meets it. -/
theorem faceAdj_of_across {D : ℕ} {L : List Cube} (ht : Tiles D L) {K A : Cube} (hK : K ∈ L)
    (hA : A ∈ L) (f : Fin 6) {q : Fin 3 → ℕ}
    (hq : q (axis f) = if bit f = 1 then K.pos D (axis f) + K.w D else K.pos D (axis f) - 1)
    (hlow : bit f = 0 → 0 < K.pos D (axis f))
    (htan : ∀ s, s ≠ axis f → K.pos D s ≤ q s ∧ q s < K.pos D s + K.w D)
    (hAq : InCube D A q) : FaceAdj D K f A := by
  have hKw := w_pos D K
  have hAw := w_pos D A
  have hAt := hAq (axis f)
  have ho : ∀ s, s ≠ axis f → K.pos D s < A.pos D s + A.w D ∧ A.pos D s < K.pos D s + K.w D :=
    fun s hs => by have := htan s hs; have := hAq s; constructor <;> omega
  rcases bit_cases f with hb | hb
  · rw [hb] at hq
    simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false] at hq
    have hpos := hlow hb
    have hKq : InCube D K (Function.update q (axis f) (q (axis f) + 1)) := by
      intro s
      by_cases hs : s = axis f
      · subst hs; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hs]; exact htan s hs
    have hne : A ≠ K := by rintro rfl; omega
    have e := (tiles_step ht hA hK hne hAq hKq).1
    apply faceAdj_mk _ ho
    rw [hb]
    simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false]
    omega
  · rw [hb, if_pos rfl] at hq
    have hKq : InCube D K (Function.update q (axis f) (q (axis f) - 1)) := by
      intro s
      by_cases hs : s = axis f
      · subst hs; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hs]; exact htan s hs
    have hne : K ≠ A := by rintro rfl; omega
    have hupd : Function.update (Function.update q (axis f) (q (axis f) - 1)) (axis f)
        (Function.update q (axis f) (q (axis f) - 1) (axis f) + 1) = q := by
      rw [Function.update_idem, Function.update_self, show q (axis f) - 1 + 1 = q (axis f) by omega,
        Function.update_eq_self]
    have e := (tiles_step ht hK hA hne hKq (by rw [hupd]; exact hAq)).2
    rw [Function.update_self] at e
    apply faceAdj_mk _ ho
    rw [hb, if_pos rfl]
    omega

/-- The leaves of a tiling meeting one face of a leaf `K` are joined by face adjacencies among
themselves: a relation that is reflexive, symmetric and transitive, and holds between two of them
whenever they share a face, holds between any two of them. -/
theorem face_neighbours_related {D : ℕ} {L : List Cube} (ht : Tiles D L) {K : Cube} (hK : K ∈ L)
    (f : Fin 6) (R : Cube → Cube → Prop) (hrefl : ∀ A, R A A) (hsymm : ∀ A B, R A B → R B A)
    (htrans : ∀ A B C, R A B → R B C → R A C)
    (hstep : ∀ A ∈ L, ∀ B ∈ L, FaceAdj D K f A → FaceAdj D K f B → ∀ g, FaceAdj D A g B →
      R A B) :
    ∀ F ∈ L, ∀ M ∈ L, FaceAdj D K f F → FaceAdj D K f M → R F M := by
  intro F hF M hM hKF hKM
  have hKw := w_pos D K
  have hFw := w_pos D F
  have h1t := tan1_ne (axis f)
  have h2t := tan2_ne (axis f)
  have h21 := tan2_ne_tan1 (axis f)
  have hKb := pos_add_w_le ht hK
  have hFb := pos_add_w_le ht hF
  have hFn := faceAdj_normal hKF
  let X := if bit f = 1 then K.pos D (axis f) + K.w D else K.pos D (axis f) - 1
  have hX : X < 2 ^ D := by
    have := hFb (axis f)
    simp only [X]
    split_ifs at hFn ⊢ <;> omega
  have hlow : bit f = 0 → 0 < K.pos D (axis f) := by
    intro hb
    rw [hb] at hFn
    simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false] at hFn
    omega
  let p0 : Fin 3 → ℕ := fun s => if s = axis f then X else K.pos D s
  let pt : ℕ → ℕ → Fin 3 → ℕ := fun a₁ a₂ =>
    Function.update (Function.update p0 (tan1 (axis f)) a₁) (tan2 (axis f)) a₂
  have pt_t : ∀ a₁ a₂, pt a₁ a₂ (axis f) = X := fun a₁ a₂ => by
    simp only [pt, p0, Function.update_of_ne h2t.symm, Function.update_of_ne h1t.symm, if_true]
  have pt_1 : ∀ a₁ a₂, pt a₁ a₂ (tan1 (axis f)) = a₁ := fun a₁ a₂ => by
    simp only [pt, Function.update_of_ne h21.symm, Function.update_self]
  have pt_2 : ∀ a₁ a₂, pt a₁ a₂ (tan2 (axis f)) = a₂ := fun a₁ a₂ => by
    simp only [pt, Function.update_self]
  have pt_base : ∀ a₁, pt a₁ (K.pos D (tan2 (axis f))) =
      Function.update p0 (tan1 (axis f)) a₁ := fun a₁ => by
    simp only [pt]
    apply Function.update_eq_self_iff.2
    rw [Function.update_of_ne h21]
    simp only [p0, if_neg h2t]
  have p0_base : Function.update p0 (tan1 (axis f)) (K.pos D (tan1 (axis f))) = p0 := by
    apply Function.update_eq_self_iff.2
    simp only [p0, if_neg h1t]
  have hface : ∀ a₁ a₂, K.pos D (tan1 (axis f)) ≤ a₁ → a₁ < K.pos D (tan1 (axis f)) + K.w D →
      K.pos D (tan2 (axis f)) ≤ a₂ → a₂ < K.pos D (tan2 (axis f)) + K.w D → ∀ A ∈ L,
        InCube D A (pt a₁ a₂) → FaceAdj D K f A := by
    intro a₁ a₂ h1 h2 h3 h4 A hA hAc
    refine faceAdj_of_across ht hK hA f (pt_t a₁ a₂) hlow (fun s hs => ?_) hAc
    rcases axes_cover (axis f) s with e | e | e
    · exact absurd e hs
    · rw [e, pt_1]; exact ⟨h1, h2⟩
    · rw [e, pt_2]; exact ⟨h3, h4⟩
  have hbnd : ∀ a₁ a₂, a₁ < K.pos D (tan1 (axis f)) + K.w D →
      a₂ < K.pos D (tan2 (axis f)) + K.w D → ∀ s, pt a₁ a₂ s < 2 ^ D := by
    intro a₁ a₂ h1 h2 s
    have := hKb (tan1 (axis f))
    have := hKb (tan2 (axis f))
    rcases axes_cover (axis f) s with e | e | e
    · rw [e, pt_t]; exact hX
    · rw [e, pt_1]; omega
    · rw [e, pt_2]; omega
  -- every leaf at a point of the face is related to the leaf at the corner
  have hcorner := hKb (tan1 (axis f))
  have hcorner2 := hKb (tan2 (axis f))
  obtain ⟨A₀, hA₀, hA₀c⟩ := tiles_cover ht (p := p0) (by
    rw [← p0_base, ← pt_base]; exact hbnd _ _ (by omega) (by omega))
  have hreach : ∀ a₁ a₂, K.pos D (tan1 (axis f)) ≤ a₁ → a₁ < K.pos D (tan1 (axis f)) + K.w D →
      K.pos D (tan2 (axis f)) ≤ a₂ → a₂ < K.pos D (tan2 (axis f)) + K.w D → ∀ B ∈ L,
        InCube D B (pt a₁ a₂) → R A₀ B := by
    intro a₁ a₂ h1 h2 h3 h4 B hB hBc
    obtain ⟨C, hC, hCc⟩ := tiles_cover ht (hbnd a₁ (K.pos D (tan2 (axis f))) h2 (by omega))
    have r1 := walk_line ht R hrefl htrans p0 (tan1 (axis f))
      (a := K.pos D (tan1 (axis f))) (b := K.pos D (tan1 (axis f)) + K.w D - 1)
      (fun s hs => by
        have := hbnd (K.pos D (tan1 (axis f))) (K.pos D (tan2 (axis f))) (by omega) (by omega) s
        rw [pt_base, p0_base] at this; exact this) (by omega)
      (fun k hk1 hk2 A hA B' hB' hAc hBc' hAB => hstep A hA B' hB'
        (hface k _ hk1 (by omega) le_rfl (by omega) A hA (by rw [pt_base]; exact hAc))
        (hface (k + 1) _ (by omega) (by omega) le_rfl (by omega) B' hB'
          (by rw [pt_base]; exact hBc')) _ hAB)
      hA₀ (by rw [p0_base]; exact hA₀c) a₁ h1 (by omega) C hC (by rw [← pt_base]; exact hCc)
    have r2 := walk_line ht R hrefl htrans (Function.update p0 (tan1 (axis f)) a₁) (tan2 (axis f))
      (a := K.pos D (tan2 (axis f))) (b := K.pos D (tan2 (axis f)) + K.w D - 1)
      (fun s _ => by
        have := hbnd a₁ (K.pos D (tan2 (axis f))) h2 (by omega) s
        rw [pt_base] at this
        exact this) (by omega)
      (fun k hk1 hk2 A hA B' hB' hAc hBc' hAB => hstep A hA B' hB'
        (hface a₁ k h1 h2 hk1 (by omega) A hA hAc)
        (hface a₁ (k + 1) h1 h2 (by omega) (by omega) B' hB' hBc') _ hAB)
      hC hCc a₂ h3 (by omega) B hB hBc
    exact htrans _ _ _ r1 r2
  have hat : ∀ N ∈ L, FaceAdj D K f N → ∃ a₁ a₂, K.pos D (tan1 (axis f)) ≤ a₁ ∧
      a₁ < K.pos D (tan1 (axis f)) + K.w D ∧ K.pos D (tan2 (axis f)) ≤ a₂ ∧
      a₂ < K.pos D (tan2 (axis f)) + K.w D ∧ InCube D N (pt a₁ a₂) := by
    intro N hN hKN
    have hNw := w_pos D N
    obtain ⟨o1, o2⟩ := faceAdj_open hKN (tan1 (axis f)) h1t
    obtain ⟨o3, o4⟩ := faceAdj_open hKN (tan2 (axis f)) h2t
    have hNn := faceAdj_normal hKN
    refine ⟨max (K.pos D (tan1 (axis f))) (N.pos D (tan1 (axis f))),
      max (K.pos D (tan2 (axis f))) (N.pos D (tan2 (axis f))), by omega, by omega, by omega,
      by omega, fun s => ?_⟩
    rcases axes_cover (axis f) s with e | e | e
    · rw [e, pt_t]
      simp only [X]
      split_ifs at hNn ⊢ <;> omega
    · rw [e, pt_1]; constructor <;> omega
    · rw [e, pt_2]; constructor <;> omega
  obtain ⟨a₁, a₂, h1, h2, h3, h4, hFc⟩ := hat F hF hKF
  obtain ⟨b₁, b₂, g1, g2, g3, g4, hMc⟩ := hat M hM hKM
  exact htrans _ _ _ (hsymm _ _ (hreach a₁ a₂ h1 h2 h3 h4 F hF hFc))
    (hreach b₁ b₂ g1 g2 g3 g4 M hM hMc)

/-! ## The area identity on a tiling -/

theorem side_eq_units {D : ℕ} {K : Cube} (h : K.l ≤ D) : side K = (K.w D : ℚ) / 2 ^ D := by
  have e : (2 : ℚ) ^ D = 2 ^ K.l * 2 ^ (D - K.l) := by rw [← pow_add]; congr 1; omega
  unfold side Cube.w
  rw [e]
  push_cast
  field_simp

/-- On a tiling the overlap areas of every face of a leaf that meets a leaf sum to its area. -/
theorem covers_of_tiles {D : ℕ} {L : List Cube} (ht : Tiles D L) :
    (cubeIncidence D).Covers L.toFinset := by
  intro K hK f hb
  have hK' := List.mem_toFinset.1 hK
  simp only [Incidence.Boundary, not_forall, not_not] at hb
  obtain ⟨M₀, hM₀, hadj₀⟩ := hb
  have hM₀' := List.mem_toFinset.1 hM₀
  have h1t := tan1_ne (axis f)
  have h2t := tan2_ne (axis f)
  have h21 := tan2_ne_tan1 (axis f)
  have hKw := w_pos D K
  have hKb := pos_add_w_le ht hK'
  have hM₀b := pos_add_w_le ht hM₀' (axis f)
  have hM₀w := w_pos D M₀
  have hn₀ := faceAdj_normal hadj₀
  let S := L.toFinset.filter (fun M => FaceAdj D K f M)
  have key : ∑ M ∈ S, ovlUnits D K f M = K.w D * K.w D := by
    unfold ovlUnits run
    refine sum_area_eq_of_face_covered S (K.pos D (tan1 (axis f))) (K.w D)
      (K.pos D (tan2 (axis f))) (K.w D) (fun M => M.pos D (tan1 (axis f))) (fun M => M.w D)
      (fun M => M.pos D (tan2 (axis f))) (fun M => M.w D) ?_ ?_
    · intro M hM M' hM' hne
      simp only [S, Finset.coe_filter, List.mem_toFinset, Set.mem_setOf_eq] at hM hM'
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz hz'
      simp only [rect, Finset.mem_product, Finset.mem_Ico] at hz hz'
      apply hne
      apply tiles_separated ht hM.1 hM'.1
      intro s
      have := w_pos D M
      have := w_pos D M'
      rcases axes_cover (axis f) s with e | e | e
      · rw [e]
        have n1 := faceAdj_normal hM.2
        have n2 := faceAdj_normal hM'.2
        split_ifs at n1 n2 <;> constructor <;> omega
      · rw [e]; constructor <;> omega
      · rw [e]; constructor <;> omega
    · intro z hz
      simp only [rect, Finset.mem_product, Finset.mem_Ico] at hz
      let X := if bit f = 1 then K.pos D (axis f) + K.w D else K.pos D (axis f) - 1
      let q : Fin 3 → ℕ := fun s =>
        if s = axis f then X else if s = tan1 (axis f) then z.1 else z.2
      have q_t : q (axis f) = X := by simp only [q, if_true]
      have q_1 : q (tan1 (axis f)) = z.1 := by simp only [q, if_neg h1t, if_true]
      have q_2 : q (tan2 (axis f)) = z.2 := by simp only [q, if_neg h2t, if_neg h21]
      have hlow : bit f = 0 → 0 < K.pos D (axis f) := by
        intro hb0
        rw [hb0] at hn₀
        simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false] at hn₀
        omega
      have hq : ∀ s, q s < 2 ^ D := by
        intro s
        have := hKb (tan1 (axis f))
        have := hKb (tan2 (axis f))
        rcases axes_cover (axis f) s with e | e | e
        · rw [e, q_t]; simp only [X]; split_ifs at hn₀ ⊢ <;> omega
        · rw [e, q_1]; omega
        · rw [e, q_2]; omega
      obtain ⟨Q, hQ, hQc⟩ := tiles_cover ht hq
      have hKQ : FaceAdj D K f Q := by
        refine faceAdj_of_across ht hK' hQ f q_t hlow (fun s hs => ?_) hQc
        rcases axes_cover (axis f) s with e | e | e
        · exact absurd e hs
        · rw [e, q_1]; exact hz.1
        · rw [e, q_2]; exact hz.2
      refine ⟨Q, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, List.mem_toFinset]; exact ⟨hQ, hKQ⟩
      · have c1 := hQc (tan1 (axis f))
        have c2 := hQc (tan2 (axis f))
        rw [q_1] at c1
        rw [q_2] at c2
        simp only [rect, Finset.mem_product, Finset.mem_Ico]
        exact ⟨c1, c2⟩
  have hside := side_eq_units (ht.1 K hK').1
  rw [hside, ← Finset.sum_filter]
  change _ = ∑ M ∈ S, (ovlUnits D K f M : ℚ) / 4 ^ D
  rw [← Finset.sum_div]
  have e4 : (4 : ℚ) ^ D = (2 ^ D) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hk : (∑ M ∈ S, (ovlUnits D K f M : ℚ)) = (K.w D : ℚ) * K.w D := by exact_mod_cast key
  rw [e4, hk]
  ring

/-! ## Gap zero and the slot identity -/

/-- (R): a zero residual on face `f` of `K` reads
`traceFlux - side K ^ 2 * potential K = sgn f * massSlot u q K f`. -/
theorem slot_identity {D : ℕ} {L : List Cube} {u q : Flux} {dual : Dual} {K : Cube} {f : Fin 6}
    (h : residual D L u q dual K f = 0) :
    traceFlux (cubeIncidence D) L.toFinset dual.trace K f - side K ^ 2 * dual.potential K =
      sgn f * massSlot u q K f := by
  unfold DualGap.residual dualSlot at h
  linear_combination (-sgn f) * h +
    (side K ^ 2 * dual.potential K - traceFlux (cubeIncidence D) L.toFinset dual.trace K f) *
      sgn_mul_self f

/-- The common hypotheses: a tiling, a mismatch in `S⁻¹ ℤ` on every slot of a leaf, and zero
residuals on every slot of a leaf. -/
structure Setting (D S : ℕ) (L : List Cube) (u q : Flux) (dual : Dual) : Prop where
  tiles : Tiles D L
  words : ∀ K ∈ L, ∀ f, ∃ z : ℤ, u K f - q K f = z / S
  zero : ∀ K ∈ L, ∀ f, residual D L u q dual K f = 0

theorem inLat_sgn_mass {D S : ℕ} {K : Cube} (hK : K.l ≤ D) (a b : ℤ) (f : Fin 6) :
    InLat (6 * 2 ^ D * S) (sgn f * (side K * (2 * ((a : ℚ) / S) + (b : ℚ) / S) / 6)) := by
  have hm := inLat_level (S := S) hK a b
  rcases sgn_cases f with h | h <;> rw [h]
  · exact hm.congr (by unfold side; ring)
  · exact hm.neg.congr (by unfold side; ring)

/-- On a slot whose integrated trace is `side K ^ 2` times the trace of `K` there, trace minus
potential lies in `(6 * 2 ^ D * S)⁻¹ ℤ`. -/
theorem inLat_of_traceFlux {D S : ℕ} {L : List Cube} {u q : Flux} {dual : Dual}
    (hs : Setting D S L u q dual) {K : Cube} (hK : K ∈ L) {f : Fin 6}
    (htf : traceFlux (cubeIncidence D) L.toFinset dual.trace K f =
      side K ^ 2 * dual.trace K f) :
    InLat (6 * 2 ^ D * S) (dual.trace K f - dual.potential K) := by
  have hR := slot_identity (hs.zero K hK f)
  rw [htf] at hR
  obtain ⟨a, ha⟩ := hs.words K hK f
  obtain ⟨b, hb⟩ := hs.words K hK (partner f)
  unfold massSlot at hR
  rw [ha, hb] at hR
  have hside : side K ^ 2 ≠ 0 := pow_ne_zero 2 (side_ne_zero K)
  have e : dual.trace K f - dual.potential K =
      sgn f * (side K * (2 * ((a : ℚ) / S) + (b : ℚ) / S) / 6) := by
    apply mul_left_cancel₀ hside
    linear_combination hR
  rw [e]
  exact inLat_sgn_mass (hs.tiles.1 K hK).1 a b f

theorem traceFlux_of_readOwn {D : ℕ} {L : List Cube}
    (hcov : (cubeIncidence D).Covers L.toFinset) {K : Cube} (hK : K ∈ L) {f : Fin 6}
    (hr : ReadOwn D L K f) (t : Flux) :
    traceFlux (cubeIncidence D) L.toFinset t K f = side K ^ 2 * t K f := by
  unfold traceFlux
  split_ifs with hb
  · rfl
  · rw [hcov K (List.mem_toFinset.2 hK) f hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM => ?_
    split_ifs with ha
    · rw [carried, if_pos (hr M (List.mem_toFinset.1 hM) ha)]
    · simp

theorem readOwn_inLat {D S : ℕ} {L : List Cube} {u q : Flux} {dual : Dual}
    (hs : Setting D S L u q dual) {K : Cube} (hK : K ∈ L) {f : Fin 6} (hr : ReadOwn D L K f) :
    InLat (6 * 2 ^ D * S) (dual.trace K f - dual.potential K) :=
  inLat_of_traceFlux hs hK (traceFlux_of_readOwn (covers_of_tiles hs.tiles) hK hr dual.trace)

/-! ## Equal-level faces and hanging faces -/

theorem equal_level_step {D S : ℕ} {L : List Cube} {u q : Flux} {dual : Dual}
    (hs : Setting D S L u q dual) (hdual : StrongDual D L dual) {K M : Cube} (hK : K ∈ L)
    (hM : M ∈ L) {f : Fin 6} (hadj : FaceAdj D K f M) (hl : M.l = K.l) :
    InLat (6 * 2 ^ D * S) (dual.potential K - dual.potential M) := by
  have hadj' : FaceAdj D M (partner f) K := (faceAdj_symm D K f M).1 hadj
  have e1 := readOwn_inLat hs hK (readOwn_of_le hs.tiles hM hadj hl.le)
  have e2 := readOwn_inLat hs hM (readOwn_of_le hs.tiles hK hadj' hl.ge)
  have tie : dual.trace K f = dual.trace M (partner f) :=
    hdual K (List.mem_toFinset.2 hK) M (List.mem_toFinset.2 hM) f hadj hl
  exact (e2.sub e1).congr (by rw [tie]; ring)

theorem fine_neighbours_inLat {D S : ℕ} {L : List Cube} {u q : Flux} {dual : Dual}
    (hs : Setting D S L u q dual) (hdual : StrongDual D L dual) {K : Cube} (hK : K ∈ L)
    {f : Fin 6} (hfine : ∀ F ∈ L, FaceAdj D K f F → F.l = K.l + 1) :
    ∀ F ∈ L, ∀ M ∈ L, FaceAdj D K f F → FaceAdj D K f M →
      InLat (6 * 2 ^ D * S) (dual.potential F - dual.potential M) :=
  face_neighbours_related hs.tiles hK f
    (fun A B => InLat (6 * 2 ^ D * S) (dual.potential A - dual.potential B))
    (inLat_diff_refl _ _) (fun _ _ => inLat_diff_symm) (fun _ _ _ => inLat_diff_trans)
    (fun A hA B hB hKA hKB _ hAB => equal_level_step hs hdual hA hB hAB
      (by rw [hfine A hA hKA, hfine B hB hKB]))

/-- Face-adjacent cubes are in contact of dimension two. -/
theorem contact_of_faceAdj {D : ℕ} {K M : Cube} {f : Fin 6} (h : FaceAdj D K f M) :
    Contact D 2 K M := by
  have hK := w_pos D K
  have hM := w_pos D M
  have hn := faceAdj_normal h
  have hnot : ¬ AxisOpen D K M (axis f) := by
    unfold AxisOpen IvOpen
    split_ifs at hn <;> omega
  have hopen : ∀ s, s ≠ axis f → AxisOpen D K M s := fun s hs =>
    ⟨hK, hM, (faceAdj_open h s hs).1, (faceAdj_open h s hs).2⟩
  have hmeet : ∀ s, IvMeet (K.pos D s) (K.w D) (M.pos D s) (M.w D) := by
    intro s
    unfold IvMeet
    by_cases hs : s = axis f
    · rw [hs]; split_ifs at hn <;> omega
    · obtain ⟨o1, o2⟩ := faceAdj_open h s hs; omega
  have hcount : openAxes D K M = 2 := by
    unfold openAxes
    have h1 := hopen (tan1 (axis f)) (tan1_ne _)
    have h2 := hopen (tan2 (axis f)) (tan2_ne _)
    rcases fin3_cases (axis f) with e | e | e <;> rw [e] at hnot h1 h2 <;>
      simp only [tan1, tan2] at h1 h2
    · rw [if_neg hnot, if_pos h1, if_pos h2]
    · rw [if_pos h1, if_neg hnot, if_pos h2]
    · rw [if_pos h1, if_pos h2, if_neg hnot]
  exact ⟨⟨hmeet 0, hmeet 1, hmeet 2⟩, by omega, by omega⟩

/-- On a face-balanced tiling, every leaf meeting a face of `K` that meets a strictly finer leaf is
one level finer than `K` and has overlap weight a quarter of the face area. -/
theorem hanging_face {D : ℕ} {L : List Cube} (ht : Tiles D L) (hbal : Balanced D 2 L)
    {K M : Cube} (hK : K ∈ L) (hM : M ∈ L) {f : Fin 6} (hadj : FaceAdj D K f M)
    (hlt : K.l < M.l) :
    ∀ F ∈ L, FaceAdj D K f F → F.l = K.l + 1 ∧ (cubeIncidence D).ovl K f F = side K ^ 2 / 4 := by
  intro F hF hKF
  have h1 := finer_of_hanging ht hM hF hadj hlt hKF
  have h2 := hbal F hF K hK (contact_of_faceAdj ((faceAdj_symm D K f F).1 hKF))
  have hFl : F.l = K.l + 1 := by omega
  refine ⟨hFl, ?_⟩
  have hFK : FaceAdj D F (partner f) K := (faceAdj_symm D K f F).1 hKF
  have r : ∀ s, s ≠ axis f → run D K F s = F.w D := by
    intro s hs
    obtain ⟨c1, c2⟩ := tan_contained hFK (by omega) s (by rwa [axis_partner])
    unfold run
    omega
  have hu : ovlUnits D K f F = F.w D * F.w D := by
    unfold ovlUnits
    rw [r _ (tan1_ne _), r _ (tan2_ne _)]
  show (ovlUnits D K f F : ℚ) / 4 ^ D = side K ^ 2 / 4
  have e4 : (4 : ℚ) ^ D = (2 ^ D) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hFu := side_eq_units (ht.1 F hF).1
  have hside : side F = side K / 2 := by unfold side; rw [hFl, pow_succ]; field_simp
  rw [hu, e4]
  push_cast
  calc (F.w D : ℚ) * F.w D / (2 ^ D) ^ 2 = ((F.w D : ℚ) / 2 ^ D) ^ 2 := by ring
    _ = side F ^ 2 := by rw [hFu]
    _ = side K ^ 2 / 4 := by rw [hside]; ring

/-- A tiling with face balance has `QuarterFaces`. -/
theorem quarterFaces_of_tiles {D : ℕ} {L : List Cube} (ht : Tiles D L)
    (hbal : Balanced D 2 L) : QuarterFaces D L :=
  fun _ hK _ _ hM ha hlt F hF hKF => hanging_face ht hbal hK hM ha hlt F hF hKF

/-- On a tiling with face balance, `Weak` and `HangingSum` agree for every field. -/
theorem weak_iff_hangingSum_of_tiles {D : ℕ} {L : List Cube} (ht : Tiles D L)
    (hbal : Balanced D 2 L) (u : Flux) : Weak D L u ↔ HangingSum D L u :=
  weak_iff_hangingSum (covers_of_tiles ht) (quarterFaces_of_tiles ht hbal) u

theorem hanging_step {D S : ℕ} {L : List Cube} {u q : Flux} {dual : Dual}
    (hs : Setting D S L u q dual) (hbal : Balanced D 2 L) (hdual : StrongDual D L dual)
    {K M : Cube} (hK : K ∈ L) (hM : M ∈ L) {f : Fin 6} (hadj : FaceAdj D K f M)
    (hlt : K.l < M.l) :
    InLat (4 * (6 * 2 ^ D * S)) (dual.potential M - dual.potential K) := by
  have ht := hs.tiles
  have hfine : ∀ F ∈ L, FaceAdj D K f F → F.l = K.l + 1 := fun F hF hKF =>
    (hanging_face ht hbal hK hM hadj hlt F hF hKF).1
  have hovl : ∀ F ∈ L, FaceAdj D K f F → (cubeIncidence D).ovl K f F = side K ^ 2 / 4 :=
    fun F hF hKF => (hanging_face ht hbal hK hM hadj hlt F hF hKF).2
  have hb : ¬ (cubeIncidence D).Boundary L.toFinset K f :=
    fun h => h M (List.mem_toFinset.2 hM) hadj
  set A := L.toFinset.filter (fun F => FaceAdj D K f F) with hA
  have hsum : ∀ g : Cube → ℚ, (∑ F ∈ L.toFinset, if (cubeIncidence D).adj K f F then
      (cubeIncidence D).ovl K f F * g F else 0) = ∑ F ∈ A, side K ^ 2 / 4 * g F := by
    intro g
    rw [hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun F hF => ?_
    split_ifs with h1 h2 h2
    · rw [hovl F (List.mem_toFinset.1 hF) h1]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  have hcovA : ∑ F ∈ A, side K ^ 2 / 4 = side K ^ 2 := by
    have h1 := hsum (fun _ => 1)
    simp only [mul_one] at h1
    rw [← h1]
    exact (covers_of_tiles ht K (List.mem_toFinset.2 hK) f hb).symm
  have hTF : traceFlux (cubeIncidence D) L.toFinset dual.trace K f =
      ∑ F ∈ A, side K ^ 2 / 4 * dual.trace F (partner f) := by
    rw [← hsum]
    unfold traceFlux
    rw [if_neg hb]
    refine Finset.sum_congr rfl fun F hF => ?_
    split_ifs with h1
    · rw [carried, if_neg (by have := hfine F (List.mem_toFinset.1 hF) h1; omega)]
    · rfl
  have hR := slot_identity (hs.zero K hK f)
  rw [hTF] at hR
  obtain ⟨a, ha⟩ := hs.words K hK f
  obtain ⟨b, hb'⟩ := hs.words K hK (partner f)
  unfold massSlot at hR
  rw [ha, hb'] at hR
  let g : Cube → ℚ := fun F =>
    (dual.trace F (partner f) - dual.potential F) + (dual.potential F - dual.potential M)
  have hg : ∀ F ∈ A, InLat (6 * 2 ^ D * S) (g F) := by
    intro F hF
    rw [hA, Finset.mem_filter, List.mem_toFinset] at hF
    exact (readOwn_inLat hs hF.1 (readOwn_of_le ht hK ((faceAdj_symm D K f F).1 hF.2)
      (by have := hfine F hF.1 hF.2; omega))).add
      (fine_neighbours_inLat hs hdual hK hfine F hF.1 M hM hF.2 hadj)
  have hsplit : ∑ F ∈ A, side K ^ 2 / 4 * dual.trace F (partner f) =
      side K ^ 2 / 4 * ∑ F ∈ A, g F + side K ^ 2 * dual.potential M := by
    have e : ∀ F ∈ A, side K ^ 2 / 4 * dual.trace F (partner f) =
        side K ^ 2 / 4 * g F + side K ^ 2 / 4 * dual.potential M := fun F _ => by
      simp only [g]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcovA]
  rw [hsplit] at hR
  have key : 4 * (dual.potential M - dual.potential K) =
      4 * (sgn f * (side K * (2 * ((a : ℚ) / S) + (b : ℚ) / S) / 6)) - ∑ F ∈ A, g F := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (side_ne_zero K))
    linear_combination 4 * hR
  apply InLat.quarter
  rw [key]
  exact (((inLat_sgn_mass (ht.1 K hK).1 a b f).intMul 4).congr (by push_cast; ring)).sub
    (InLat.sum A g hg)

/-! ## Shifted duals -/

theorem traceFlux_shift {D : ℕ} {L : List Cube} (hcov : (cubeIncidence D).Covers L.toFinset)
    {K : Cube} (hK : K ∈ L) {f : Fin 6} (t t' : Flux) (c : ℚ)
    (hbd : (cubeIncidence D).Boundary L.toFinset K f → t' K f = t K f - c)
    (hcar : ∀ M ∈ L, FaceAdj D K f M → carried t' K f M = carried t K f M - c) :
    traceFlux (cubeIncidence D) L.toFinset t' K f =
      traceFlux (cubeIncidence D) L.toFinset t K f - c * side K ^ 2 := by
  unfold traceFlux
  split_ifs with hb
  · rw [hbd hb]; ring
  · rw [hcov K (List.mem_toFinset.2 hK) f hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M hM => ?_
    split_ifs with ha
    · rw [hcar M (List.mem_toFinset.1 hM) ha]; ring
    · simp

theorem gap_eq_of_shift {D : ℕ} {L : List Cube} {u q : Flux} {dual dual' : Dual} (c : ℚ)
    (hp : ∀ K ∈ L, dual'.potential K = dual.potential K - c)
    (htf : ∀ K ∈ L, ∀ f, traceFlux (cubeIncidence D) L.toFinset dual'.trace K f =
      traceFlux (cubeIncidence D) L.toFinset dual.trace K f - c * side K ^ 2) :
    gap D L u q dual' = gap D L u q dual := by
  unfold gap
  congr 1
  apply List.map_congr_left
  intro K hK
  have hr : DualGap.residual D L u q dual' K = DualGap.residual D L u q dual K := by
    funext f
    unfold DualGap.residual dualSlot
    rw [hp K hK, htf K hK f]
    ring
  unfold leafGap
  rw [hr]

theorem four_mul_scale (D S : ℕ) : (4 : ℚ) * (6 * 2 ^ D * S) = 6 * 2 ^ (D + 2) * S := by
  rw [pow_add]; ring

/-! ## The strong class -/

/-- Strong class on a tiling with face balance `Balanced D 2`. Let the mismatch `u - q` lie in
`S⁻¹ ℤ` on every slot of a leaf and let a strong dual have gap zero at `u` and `q`. Then shifting
all its potentials and traces by one constant `c` and setting to zero the traces on the slots that
`traceFlux` never reads (those failing `ReadOwn`) gives a strong dual with gap zero whose
potentials and traces on the leaves lie in `(6 * 2 ^ (D + 2) * S)⁻¹ ℤ`. -/
theorem strong_dual_scale {D S : ℕ} {L : List Cube} (ht : Tiles D L) (hbal : Balanced D 2 L)
    {u q : Flux} (hw : ∀ K ∈ L, ∀ f, ∃ z : ℤ, u K f - q K f = z / S) {dual : Dual}
    (hdual : StrongDual D L dual) (hgap : gap D L u q dual = 0) :
    ∃ dual' : Dual, StrongDual D L dual' ∧ gap D L u q dual' = 0 ∧
      (∃ c : ℚ, ∀ K ∈ L, dual'.potential K = dual.potential K - c ∧
        ∀ f, dual'.trace K f = if ReadOwn D L K f then dual.trace K f - c else 0) ∧
      ∀ K ∈ L, (∃ z : ℤ, dual'.potential K = z / (6 * 2 ^ (D + 2) * S)) ∧
        ∀ f, ∃ z : ℤ, dual'.trace K f = z / (6 * 2 ^ (D + 2) * S) := by
  have hs : Setting D S L u q dual :=
    ⟨ht, hw, fun K hK f => residual_eq_zero_of_gap_eq_zero hgap hK f⟩
  obtain ⟨O, hO, -⟩ := tiles_cover ht (p := fun _ => 0) (fun _ => Nat.two_pow_pos D)
  have hconn : ∀ K ∈ L, ∀ M ∈ L,
      InLat (4 * (6 * 2 ^ D * S)) (dual.potential K - dual.potential M) := by
    refine tiles_connected ht _ (inLat_diff_refl _ _) (fun _ _ => inLat_diff_symm)
      (fun _ _ _ => inLat_diff_trans) ?_
    intro A hA B hB f hAB
    rcases lt_trichotomy A.l B.l with h | h | h
    · exact inLat_diff_symm (hanging_step hs hbal hdual hA hB hAB h)
    · exact (equal_level_step hs hdual hA hB hAB h.symm).four_mul
    · exact hanging_step hs hbal hdual hB hA ((faceAdj_symm D A f B).1 hAB) h
  let c := dual.potential O
  let dual' : Dual := ⟨fun K => dual.potential K - c,
    fun K f => if ReadOwn D L K f then dual.trace K f - c else 0⟩
  refine ⟨dual', ?_, ?_, ⟨c, fun K _ => ⟨rfl, fun f => rfl⟩⟩, fun K hK => ⟨?_, fun f => ?_⟩⟩
  · intro K hK M hM f hadj hl
    have hK' := List.mem_toFinset.1 hK
    have hM' := List.mem_toFinset.1 hM
    show (if ReadOwn D L K f then dual.trace K f - c else 0) =
      (if ReadOwn D L M (partner f) then dual.trace M (partner f) - c else 0)
    rw [if_pos (readOwn_of_le ht hM' hadj hl.le),
      if_pos (readOwn_of_le ht hK' ((faceAdj_symm D K f M).1 hadj) hl.ge),
      hdual K hK M hM f hadj hl]
  · rw [gap_eq_of_shift c (fun K _ => rfl) ?_, hgap]
    intro K hK f
    refine traceFlux_shift (covers_of_tiles ht) hK dual.trace dual'.trace c ?_ ?_
    · intro hb
      show (if ReadOwn D L K f then dual.trace K f - c else 0) = _
      rw [if_pos (show ReadOwn D L K f from
        fun M hM h => absurd h (hb M (List.mem_toFinset.2 hM)))]
    · intro M hM hadj
      unfold carried
      split_ifs with hle
      · show (if ReadOwn D L K f then dual.trace K f - c else 0) = _
        rw [if_pos (readOwn_of_le ht hM hadj hle)]
      · show (if ReadOwn D L M (partner f) then dual.trace M (partner f) - c else 0) = _
        rw [if_pos (readOwn_of_le ht hK ((faceAdj_symm D K f M).1 hadj) (by omega))]
  · have h := hconn K hK O hO
    rw [four_mul_scale] at h
    exact h
  · show ∃ z : ℤ, (if ReadOwn D L K f then dual.trace K f - c else 0) = z / _
    split_ifs with hr
    · have h := ((readOwn_inLat hs hK hr).four_mul.add (hconn K hK O hO)).congr
        (show _ = dual.trace K f - c by ring)
      rw [four_mul_scale] at h
      exact h
    · exact ⟨0, by simp⟩

/-! ## The hanging-sum class -/

theorem traceFlux_of_strong_trace {D : ℕ} {L : List Cube}
    (hcov : (cubeIncidence D).Covers L.toFinset) {t : Flux} (htr : Strong D L t) {K : Cube}
    (hK : K ∈ L) (f : Fin 6) :
    traceFlux (cubeIncidence D) L.toFinset t K f = side K ^ 2 * t K f := by
  unfold traceFlux
  split_ifs with hb
  · rfl
  · rw [hcov K (List.mem_toFinset.2 hK) f hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM => ?_
    split_ifs with ha
    · unfold carried
      split_ifs
      · rfl
      · rw [strong_iff.1 htr K hK M (List.mem_toFinset.1 hM) f ha]
    · simp

/-- Hanging-sum class on every tiling, balanced or not. Let the mismatch `u - q` lie in `S⁻¹ ℤ`
on every slot of a leaf and let a hanging-sum dual have gap zero at `u` and `q`. Then shifting all
its potentials and traces by one constant `c` gives a hanging-sum dual with gap zero whose
potentials and traces on the leaves lie in `(6 * 2 ^ D * S)⁻¹ ℤ`. -/
theorem hangingSum_dual_scale {D S : ℕ} {L : List Cube} (ht : Tiles D L) {u q : Flux}
    (hw : ∀ K ∈ L, ∀ f, ∃ z : ℤ, u K f - q K f = z / S) {dual : Dual}
    (hdual : HangingSumDual D L dual) (hgap : gap D L u q dual = 0) :
    ∃ dual' : Dual, HangingSumDual D L dual' ∧ gap D L u q dual' = 0 ∧
      (∃ c : ℚ, ∀ K ∈ L, dual'.potential K = dual.potential K - c ∧
        ∀ f, dual'.trace K f = dual.trace K f - c) ∧
      ∀ K ∈ L, (∃ z : ℤ, dual'.potential K = z / (6 * 2 ^ D * S)) ∧
        ∀ f, ∃ z : ℤ, dual'.trace K f = z / (6 * 2 ^ D * S) := by
  have hs : Setting D S L u q dual :=
    ⟨ht, hw, fun K hK f => residual_eq_zero_of_gap_eq_zero hgap hK f⟩
  have hcov := covers_of_tiles ht
  have hown : ∀ K ∈ L, ∀ f, InLat (6 * 2 ^ D * S) (dual.trace K f - dual.potential K) :=
    fun K hK f => inLat_of_traceFlux hs hK (traceFlux_of_strong_trace hcov hdual hK f)
  obtain ⟨O, hO, -⟩ := tiles_cover ht (p := fun _ => 0) (fun _ => Nat.two_pow_pos D)
  have hconn : ∀ K ∈ L, ∀ M ∈ L,
      InLat (6 * 2 ^ D * S) (dual.potential K - dual.potential M) := by
    refine tiles_connected ht _ (inLat_diff_refl _ _) (fun _ _ => inLat_diff_symm)
      (fun _ _ _ => inLat_diff_trans) ?_
    intro A hA B hB f hAB
    exact ((hown B hB (partner f)).sub (hown A hA f)).congr
      (by rw [strong_iff.1 hdual A hA B hB f hAB]; ring)
  let c := dual.potential O
  let dual' : Dual := ⟨fun K => dual.potential K - c, fun K f => dual.trace K f - c⟩
  refine ⟨dual', ?_, ?_, ⟨c, fun K _ => ⟨rfl, fun f => rfl⟩⟩, fun K hK => ⟨?_, fun f => ?_⟩⟩
  · refine strong_iff.2 fun K hK M hM f hadj => ?_
    show dual.trace K f - c = dual.trace M (partner f) - c
    rw [strong_iff.1 hdual K hK M hM f hadj]
  · rw [gap_eq_of_shift c (fun K _ => rfl) ?_, hgap]
    intro K hK f
    refine traceFlux_shift hcov hK dual.trace dual'.trace c (fun _ => rfl) ?_
    intro M _ _
    unfold carried
    split_ifs <;> rfl
  · exact hconn K hK O hO
  · exact ((hown K hK f).add (hconn K hK O hO)).congr (by ring)

/-! ## Primes of the denominators -/

/-- Corollary of `strong_dual_scale`: under its hypotheses some strong dual with gap zero has no
prime but `2`, `3` and the primes of `S` in the denominator of a potential or trace of a leaf. -/
theorem strong_dual_primes {D S : ℕ} {L : List Cube} (ht : Tiles D L) (hbal : Balanced D 2 L)
    {u q : Flux} (hw : ∀ K ∈ L, ∀ f, ∃ z : ℤ, u K f - q K f = z / S) {dual : Dual}
    (hdual : StrongDual D L dual) (hgap : gap D L u q dual = 0) :
    ∃ dual' : Dual, StrongDual D L dual' ∧ gap D L u q dual' = 0 ∧
      ∀ K ∈ L, ∀ p : ℕ, p.Prime →
        (p ∣ (dual'.potential K).den ∨ ∃ f, p ∣ (dual'.trace K f).den) →
          p = 2 ∨ p = 3 ∨ p ∣ S := by
  obtain ⟨dual', h1, h2, -, h4⟩ := strong_dual_scale ht hbal hw hdual hgap
  refine ⟨dual', h1, h2, fun K hK p hp hpd => ?_⟩
  rcases hpd with h | ⟨f, h⟩
  · exact prime_of_scale (h4 K hK).1 hp h
  · exact prime_of_scale ((h4 K hK).2 f) hp h

/-- Corollary of `hangingSum_dual_scale`: under its hypotheses some hanging-sum dual with gap zero
has no prime but `2`, `3` and the primes of `S` in the denominator of a potential or trace of a
leaf. -/
theorem hangingSum_dual_primes {D S : ℕ} {L : List Cube} (ht : Tiles D L) {u q : Flux}
    (hw : ∀ K ∈ L, ∀ f, ∃ z : ℤ, u K f - q K f = z / S) {dual : Dual}
    (hdual : HangingSumDual D L dual) (hgap : gap D L u q dual = 0) :
    ∃ dual' : Dual, HangingSumDual D L dual' ∧ gap D L u q dual' = 0 ∧
      ∀ K ∈ L, ∀ p : ℕ, p.Prime →
        (p ∣ (dual'.potential K).den ∨ ∃ f, p ∣ (dual'.trace K f).den) →
          p = 2 ∨ p = 3 ∨ p ∣ S := by
  obtain ⟨dual', h1, h2, -, h4⟩ := hangingSum_dual_scale ht hw hdual hgap
  refine ⟨dual', h1, h2, fun K hK p hp hpd => ?_⟩
  rcases hpd with h | ⟨f, h⟩
  · exact prime_of_scale (h4 K hK).1 hp h
  · exact prime_of_scale ((h4 K hK).2 f) hp h

end Navier.HangingFaceFlux.NineCell.Octree.DualScale
