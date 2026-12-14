import Navier.HangingFaceFlux.NineCell.DualScale

/-! Geometry of the octree leaves used by local flux repair. -/

namespace Navier.HangingFaceFlux.NineCell.Octree.RepairGeometry

open Cube DualGap DualScale

/-- Cubes of comparable dyadic levels meeting in a unit cube are nested. -/
private theorem nested_of_point {D : ℕ} {A B : Cube} {p : Fin 3 → ℕ}
    (hl : A.l ≤ B.l) (ha : InCube D A p) (hb : InCube D B p) (s : Fin 3) :
    A.pos D s ≤ B.pos D s ∧ B.pos D s + B.w D ≤ A.pos D s + A.w D := by
  have ha' := ha s
  have hb' := hb s
  have da := w_dvd_pos (D := D) (Q := B) hl s
  have db := w_dvd_pos (D := D) (Q := B) (c := B) le_rfl s
  have dw := w_dvd (D := D) (Q := B) hl
  exact ⟨by by_contra h; have := Quadtree.aligned_le db da (by omega); omega,
    Quadtree.aligned_le db (Nat.dvd_add da dw) (by omega)⟩

private theorem eq_of_point_of_level {D : ℕ} {A B : Cube} {p : Fin 3 → ℕ}
    (hl : A.l = B.l) (ha : InCube D A p) (hb : InCube D B p) : A = B := by
  have hw : A.w D = B.w D := by simp only [Cube.w, hl]
  have hi (s : Fin 3) : A.idx s = B.idx s := by
    have h := le_antisymm (nested_of_point hl.le ha hb s).1 (nested_of_point hl.ge hb ha s).1
    unfold Cube.pos at h
    rw [hw] at h
    exact Nat.eq_of_mul_eq_mul_right (w_pos D B) h
  exact Cube.ext hl (hi 0) (hi 1) (hi 2)

/-- If one point of a dyadic cube belongs to a strictly finer leaf, every leaf
occupying any of its points is strictly finer. -/
private theorem finer_in_refined_cube {D : ℕ} {L : List Cube} (ht : Tiles D L)
    {B A F : Cube} (hA : A ∈ L) (hF : F ∈ L) (hl : B.l < F.l)
    {p q : Fin 3 → ℕ} (hBp : InCube D B p) (hAp : InCube D A p)
    (hBq : InCube D B q) (hFq : InCube D F q) : B.l < A.l := by
  by_contra! hle
  have hAq : InCube D A q := by
    intro s
    obtain ⟨h1, h2⟩ := nested_of_point hle hAp hBp s
    exact ⟨h1.trans (hBq s).1, (hBq s).2.trans_le h2⟩
  have he := tiles_unique ht hA hF (fun s => (hFq s).2.trans_le (pos_add_w_le ht hF s)) hAq hFq
  subst he
  omega

/-- A face-adjacent leaf witnesses that the equal-size cube across the face is in the domain. -/
private theorem exists_across {D : ℕ} {L : List Cube} (ht : Tiles D L)
    {K M : Cube} (hK : K ∈ L) (hM : M ∈ L) {t : Fin 3} {e : Fin 2}
    (ha : OnFace D K t e M) : ∃ B, K.across t e = some B := by
  obtain ⟨hl, hi, hj, hk⟩ := ht.1 K hK
  have hd : 2 ^ K.l * K.w D = 2 ^ D := by
    unfold Cube.w
    rw [← pow_add, Nat.add_sub_of_le hl]
  have hn := ha.1
  have hp : e = 1 → K.idx t + 1 < 2 ^ K.l := by
    intro he
    rw [if_pos he] at hn
    have hb := pos_add_w_le ht hM t
    have hw := w_pos D M
    have hlt : (K.idx t + 1) * K.w D < 2 ^ K.l * K.w D := by
      rw [hd, Nat.add_mul, one_mul]
      change K.pos D t + K.w D < 2 ^ D
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hm : e ≠ 1 → 0 < K.idx t := by
    intro he
    rw [if_neg he] at hn
    have hw := w_pos D M
    by_contra! hz
    have hz' : K.pos D t = 0 := by simp [Cube.pos, show K.idx t = 0 by omega]
    omega
  unfold Cube.across
  rw [if_pos ⟨hi, hj, hk⟩]
  dsimp only
  by_cases he : e = 1
  · rw [if_pos he, if_pos (hp he)]; exact ⟨_, rfl⟩
  · rw [if_neg he, if_pos (hm he)]; exact ⟨_, rfl⟩

/-- Positions of the equal-size cube across a face along its normal and tangent axes. -/
theorem across_indices {K B : Cube} {t : Fin 3} {e : Fin 2}
    (h : K.across t e = some B) :
    (if e = 1 then B.idx t = K.idx t + 1 else B.idx t + 1 = K.idx t) ∧
      ∀ s, s ≠ t → B.idx s = K.idx s := by
  unfold Cube.across at h
  fin_cases t <;> fin_cases e <;> simp only [Fin.isValue, Cube.idx] at h ⊢
  all_goals split_ifs at h with h1 h2
  all_goals simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals constructor
  all_goals first | (split_ifs <;> dsimp <;> omega) | (intro s hs; fin_cases s <;> simp_all)

private theorem across_positions {D : ℕ} {K B : Cube} {t : Fin 3} {e : Fin 2}
    (h : K.across t e = some B) :
    B.w D = K.w D ∧
      (if e = 1 then B.pos D t = K.pos D t + K.w D else B.pos D t + B.w D = K.pos D t) ∧
      ∀ s, s ≠ t → B.pos D s = K.pos D s := by
  obtain ⟨hn, htan⟩ := across_indices h
  have hw : B.w D = K.w D := by simp only [Cube.w, (across_spec h).1]
  refine ⟨hw, ?_, fun s hs => by simp only [Cube.pos, hw, htan s hs]⟩
  unfold Cube.pos
  split_ifs at hn ⊢
  · rw [hn, Nat.add_mul, one_mul, hw]
  · rw [← hn, Nat.add_mul, one_mul, hw]

/-- A child is indexed by its three geometric bits. -/
def childAt (B : Cube) (b : Fin 3 → Fin 2) : Cube := B.child (b 0) (b 1) (b 2)

/-- The child enumeration uses exactly the eight possible triples of bits. -/
theorem mem_children_iff {C B : Cube} : C ∈ B.children ↔ ∃ b, C = childAt B b := by
  constructor
  · intro hC
    simp only [Cube.children, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0, 0, 0], rfl⟩
    · exact ⟨![1, 0, 0], rfl⟩
    · exact ⟨![0, 1, 0], rfl⟩
    · exact ⟨![1, 1, 0], rfl⟩
    · exact ⟨![0, 0, 1], rfl⟩
    · exact ⟨![1, 0, 1], rfl⟩
    · exact ⟨![0, 1, 1], rfl⟩
    · exact ⟨![1, 1, 1], rfl⟩
  · rintro ⟨b, rfl⟩
    unfold childAt
    generalize b 0 = x
    generalize b 1 = y
    generalize b 2 = z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [Cube.children]

theorem childAt_idx (B : Cube) (b : Fin 3 → Fin 2) (s : Fin 3) :
    (childAt B b).idx s = 2 * B.idx s + (b s : ℕ) := by
  fin_cases s <;> rfl

private theorem child_pos {D : ℕ} {B : Cube} (hl : B.l < D) (b : Fin 3 → Fin 2) (s : Fin 3) :
    let C := childAt B b
    B.w D = 2 * C.w D ∧ C.pos D s = B.pos D s + (b s : ℕ) * C.w D := by
  dsimp only
  have hw : B.w D = 2 * (childAt B b).w D := by
    unfold Cube.w
    change 2 ^ (D - B.l) = 2 * 2 ^ (D - (B.l + 1))
    nth_rw 1 [show D - B.l = D - (B.l + 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  refine ⟨hw, ?_⟩
  rw [Cube.pos, Cube.pos, childAt_idx, hw]
  ring

theorem child_subset {D : ℕ} {B : Cube} (hl : B.l < D) (b : Fin 3 → Fin 2)
    {p : Fin 3 → ℕ} (h : InCube D (childAt B b) p) : InCube D B p := by
  intro s
  obtain ⟨hw, hp⟩ := child_pos hl b s
  have hs := h s
  have hbit : (b s : ℕ) = 0 ∨ (b s : ℕ) = 1 := by have := (b s).isLt; omega
  rcases hbit with hbit | hbit <;> simp only [hbit, zero_mul, one_mul, add_zero] at hp <;> omega

private theorem inDomain_across {D : ℕ} {K B : Cube} {t : Fin 3} {e : Fin 2}
    (h : K.across t e = some B) (hl : K.l ≤ D) {p : Fin 3 → ℕ} (hp : InCube D B p) :
    ∀ s, p s < 2 ^ D := by
  obtain ⟨hlB, _, _, _, hi, hj, hk⟩ := across_spec h
  intro s
  have hs : B.idx s < 2 ^ B.l := by fin_cases s <;> assumption
  apply (hp s).2.trans_le
  calc B.pos D s + B.w D = (B.idx s + 1) * B.w D := by simp [Cube.pos, Nat.add_mul]
    _ ≤ 2 ^ B.l * B.w D := Nat.mul_le_mul_right _ hs
    _ = 2 ^ D := by unfold Cube.w; rw [← pow_add]; congr 1; omega

private theorem faceAdj_iff_onFace {D : ℕ} {K M : Cube} {t : Fin 3} {e : Fin 2} :
    FaceAdj D K (faceIx t e) M ↔ OnFace D K t e M := by
  simp only [FaceAdj, axis_faceIx, bit_faceIx]

/-- The four children on the side facing the coarse leaf are actual leaves of a face-balanced
tiling. Their free tangential bits specify their positions in the two-by-two face. -/
theorem near_children_of_hanging {D : ℕ} {L : List Cube} (ht : Tiles D L)
    (hb : Balanced D 2 L) {K : Cube} {t : Fin 3} {e : Fin 2} (hh : Hanging D L K t e) :
    ∃ B, K.across t e = some B ∧ ∀ b : Fin 3 → Fin 2, b t = 1 - e →
      childAt B b ∈ L ∧ OnFace D K t e (childAt B b) := by
  obtain ⟨hK, M, hM, ha, hlt⟩ := hh
  obtain ⟨B, hac⟩ := exists_across ht hK hM ha
  have hl := (across_spec hac).1
  have hD := (ht.1 M hM).1
  have hlB : B.l < D := by omega
  obtain ⟨hwB, hnB, htan⟩ := across_positions (D := D) hac
  refine ⟨B, hac, fun b hbit => ?_⟩
  let C := childAt B b
  let x := if e = 1 then K.pos D t + K.w D else K.pos D t - 1
  let p := Function.update (C.pos D) t x
  have hpt : p t = x := Function.update_self ..
  have hps (s : Fin 3) (hs : s ≠ t) : p s = C.pos D s := Function.update_of_ne hs ..
  have hCw := w_pos D C
  have hBw := w_pos D B
  have hn (s : Fin 3) : B.w D = 2 * C.w D ∧ C.pos D s = B.pos D s + (b s : ℕ) * C.w D :=
    child_pos hlB b s
  have hCp : InCube D C p := by
    intro s
    by_cases hs : s = t
    · subst s
      obtain ⟨hw, hp⟩ := hn t
      rw [hpt]
      dsimp only [x]
      fin_cases e <;> simp at hbit hnB ⊢ <;> rw [hbit] at hp <;> norm_num at hp <;> omega
    · rw [hps s hs]; exact ⟨le_rfl, Nat.lt_add_of_pos_right hCw⟩
  have hBp := child_subset hlB b hCp
  obtain ⟨A, hA, hAp⟩ := tiles_cover ht (inDomain_across hac (by omega) hBp)
  have hadj : FaceAdj D K (faceIx t e) A := by
    refine faceAdj_of_across ht hK hA _ ?_ ?_ ?_ hAp
    · simpa only [axis_faceIx, bit_faceIx] using hpt
    · simp only [axis_faceIx, bit_faceIx]
      intro he
      subst e
      simp at hnB
      omega
    · simp only [axis_faceIx]
      intro s hs
      simpa only [htan s hs, hwB] using hBp s
  have hAl := (hanging_face ht hb hK hM (faceAdj_iff_onFace.mpr ha) hlt A hA hadj).1
  have hCl : C.l = B.l + 1 := rfl
  obtain rfl := eq_of_point_of_level (show A.l = C.l by omega) hAp hCp
  exact ⟨hA, faceAdj_iff_onFace.mp hadj⟩

/-- The four sibling leaves specified by the fixed normal bit and both free tangential bits. -/
def nearChildren (B : Cube) (t : Fin 3) (e : Fin 2) : Finset Cube :=
  ((Finset.univ : Finset (Fin 3 → Fin 2)).filter fun b => b t = 1 - e).image (childAt B)

theorem card_nearChildren (B : Cube) (t : Fin 3) (e : Fin 2) : (nearChildren B t e).card = 4 := by
  have hi : Function.Injective (childAt B) := by
    intro b b' he
    funext s
    have := congrArg (fun C : Cube => C.idx s) he
    simp only [childAt_idx] at this
    exact Fin.ext (by omega)
  rw [nearChildren, Finset.card_image_of_injective _ hi]
  fin_cases t <;> fin_cases e <;> decide

/-- The face area identity and quarter weights count exactly four distinct adjacent leaves. -/
private theorem card_hanging_neighbors {D : ℕ} {L : List Cube} (ht : Tiles D L)
    (hb : Balanced D 2 L) {K M : Cube} (hK : K ∈ L) (hM : M ∈ L) {f : Fin 6}
    (ha : FaceAdj D K f M) (hl : K.l < M.l) :
    (L.toFinset.filter fun N => FaceAdj D K f N).card = 4 := by
  let S := L.toFinset.filter fun N => FaceAdj D K f N
  have hc := covers_of_tiles ht K (List.mem_toFinset.mpr hK) f
    (fun h => h M (List.mem_toFinset.mpr hM) ha)
  have hsum : side K ^ 2 = ∑ N ∈ S, (cubeIncidence D).ovl K f N := by
    dsimp only [S]
    rw [Finset.sum_filter, hc]
    apply Finset.sum_congr rfl
    intro N _
    by_cases h : FaceAdj D K f N
    · rw [if_pos h, if_pos (show (cubeIncidence D).adj K f N from h)]
    · rw [if_neg h, if_neg (show ¬ (cubeIncidence D).adj K f N from h)]
  have hw (N : Cube) (hN : N ∈ S) : (cubeIncidence D).ovl K f N = side K ^ 2 / 4 := by
    obtain ⟨hmem, hface⟩ := Finset.mem_filter.mp hN
    exact (hanging_face ht hb hK hM ha hl N (List.mem_toFinset.mp hmem) hface).2
  have hg := hsum.trans (Finset.sum_congr rfl hw)
  simp only [Finset.sum_const, nsmul_eq_mul] at hg
  have hn : side K ^ 2 / 4 ≠ 0 := div_ne_zero (pow_ne_zero _ (side_ne_zero K)) (by norm_num)
  have hcard : (S.card : ℚ) = 4 := by
    apply mul_right_cancel₀ hn
    rw [← hg]
    ring
  exact_mod_cast hcard

/-- The complete set of adjacent mesh leaves equals the indexed two-by-two near layer. -/
theorem hanging_neighbors_eq_nearChildren {D : ℕ} {L : List Cube} (ht : Tiles D L)
    (hb : Balanced D 2 L) {K : Cube} {t : Fin 3} {e : Fin 2} (hh : Hanging D L K t e) :
    ∃ B, K.across t e = some B ∧
      L.toFinset.filter (OnFace D K t e) = nearChildren B t e := by
  obtain ⟨B, hac, hk⟩ := near_children_of_hanging ht hb hh
  obtain ⟨hK, M, hM, ha, hl⟩ := hh
  refine ⟨B, hac, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro C hC
    obtain ⟨b, hmem, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hL, hadj⟩ := hk b (Finset.mem_filter.mp hmem).2
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hL, hadj⟩
  · have hn := card_hanging_neighbors ht hb hK hM (faceAdj_iff_onFace.mpr ha) hl
    simp only [FaceAdj, axis_faceIx, bit_faceIx] at hn
    rw [hn, card_nearChildren]

/-- Ring balance bounds the level of every leaf occupying the equal-size box across a face. -/
private theorem level_in_across {D : ℕ} {L : List Cube} (hr : RingBalanced D L)
    {K A B : Cube} (hK : K ∈ L) (hA : A ∈ L) {t : Fin 3} {e : Fin 2}
    (hac : K.across t e = some B) {p : Fin 3 → ℕ} (hp : InCube D B p) (ha : InCube D A p) :
    A.l ≤ K.l + 1 := by
  obtain ⟨hw, hn, ht⟩ := across_positions (D := D) hac
  have ringAxis (s : Fin 3) : RingAxis D K A s := by
    have h1 := hp s
    have h2 := ha s
    unfold RingAxis
    by_cases hs : s = t
    · subst s; split_ifs at hn <;> omega
    · rw [ht s hs] at h1; omega
  exact hr K hK A hA ⟨ringAxis 0, ringAxis 1, ringAxis 2⟩

private theorem balanced_of_ring {D : ℕ} {L : List Cube} (hr : RingBalanced D L) :
    Balanced D 2 L := by
  intro A hA K hK h
  obtain ⟨h0, h1, h2⟩ := h.1
  apply hr K hK A hA
  unfold IvMeet at h0 h1 h2
  unfold RingAxis
  omega

/-- Ring balance on a tiling admits the full eight-child chart at every hanging face. -/
theorem chart_of_hanging_of_ringBalanced {D : ℕ} {L : List Cube}
    (ht : Tiles D L) (hr : RingBalanced D L) {K : Cube} {t : Fin 3} {e : Fin 2}
    (hh : Hanging D L K t e) : Chart L K t e := by
  obtain ⟨B, hac, hnear⟩ := near_children_of_hanging ht (balanced_of_ring hr) hh
  obtain ⟨hK, M, hM, _, hlt⟩ := hh
  have hl := (across_spec hac).1
  have hD := (ht.1 M hM).1
  have hlB : B.l < D := by omega
  let b₀ : Fin 3 → Fin 2 := fun _ => 1 - e
  let F := childAt B b₀
  have hF := (hnear b₀ rfl).1
  have hFl : B.l < F.l := Nat.lt_succ_self _
  have corner (C : Cube) : InCube D C (C.pos D) :=
    fun _ => ⟨le_rfl, Nat.lt_add_of_pos_right (w_pos D C)⟩
  have hBq := child_subset hlB b₀ (corner F)
  have allChildren (b : Fin 3 → Fin 2) : childAt B b ∈ L := by
    let C := childAt B b
    have hBp := child_subset hlB b (corner C)
    obtain ⟨A, hA, hAp⟩ := tiles_cover ht (inDomain_across hac (by omega) hBp)
    have hup := level_in_across hr hK hA hac hBp hAp
    have hlow := finer_in_refined_cube ht hA hF hFl hBp hAp hBq (corner F)
    have hCl : C.l = B.l + 1 := rfl
    have he := eq_of_point_of_level (show A.l = C.l by omega) hAp (corner C)
    change C ∈ L
    rwa [← he]
  refine ⟨hK, B, hac, fun C hC => ?_⟩
  obtain ⟨b, rfl⟩ := mem_children_iff.mp hC
  exact allChildren b

/-- On the 22-leaf vertex-balanced tiling, the hanging face still admits its four near leaves
even though it fails the full chart test. -/
theorem uncharted_near_control :
    unchartedMesh.length = 22 ∧ Tiles 3 unchartedMesh ∧ Balanced 3 0 unchartedMesh ∧
      (∃ B, (⟨1, 0, 0, 0⟩ : Cube).across 0 1 = some B ∧
        ∀ b : Fin 3 → Fin 2, b 0 = 0 →
          childAt B b ∈ unchartedMesh ∧ OnFace 3 ⟨1, 0, 0, 0⟩ 0 1 (childAt B b)) ∧
      ¬ Chart unchartedMesh ⟨1, 0, 0, 0⟩ 0 1 := by
  obtain ⟨hn, ht, hb, _, hv, hh, hc, _⟩ := unchartedMesh_spec
  refine ⟨hn, ht, hv, ?_, hc⟩
  simpa using near_children_of_hanging ht hb hh

end Navier.HangingFaceFlux.NineCell.Octree.RepairGeometry
