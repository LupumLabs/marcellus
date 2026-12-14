import Navier.HangingFaceFlux.NineCell.DualGap

/-! O6 (a): a bound on the chart `multiplicity` of `Octree`. A leaf lies in at most six charts of
every leaf list without repeats in which no member lies in a strictly coarser member
(`multiplicity_le_six_of_unnested`); every tiling is such a list (`multiplicity_le_six`). Each
counted chart gets a direction among the six faces: its own face when the leaf is the coarse cell,
otherwise the face of the parent of the leaf toward the coarse cell (`chartDir`). Two charts with
one direction would place a refined cube inside a leaf (`chart_conflict`). Controls: repeats
(`repeatedMesh_spec`) and a strictly coarser member (`nestedMesh_spec`) each allow more than six;
six is reached on a vertex-balanced tiling (`isolatedInteriorMesh_spec`), as on the face-balanced
`isolatedMesh` (`isolatedMesh_spec`). -/

namespace Navier.HangingFaceFlux.NineCell.Octree

open Cube

/-- The indices of `c`, divided by `2 ^ (c.l - X.l)`, are those of `X`. For `X.l < c.l ≤ D` the
lower corner of `c` then lies in `X` at resolution `D` (`contains_corner`). -/
def Descends (c X : Cube) : Prop := ∀ s : Fin 3, c.idx s / 2 ^ (c.l - X.l) = X.idx s

instance (c X : Cube) : Decidable (Descends c X) := by unfold Descends; infer_instance

/-- No member of `L` descends from a strictly coarser member of `L`. -/
def Unnested (L : List Cube) : Prop := ∀ X ∈ L, ∀ c ∈ L, X.l < c.l → ¬ Descends c X

instance (L : List Cube) : Decidable (Unnested L) := by unfold Unnested; infer_instance

theorem idx_child (c : Cube) (a b e : Fin 2) (s : Fin 3) :
    (c.child a b e).idx s = 2 * c.idx s + (![a, b, e] s).val := by
  fin_cases s <;> rfl

theorem mem_children_iff {A B : Cube} :
    A ∈ B.children ↔ A.l = B.l + 1 ∧ ∀ s, A.idx s / 2 = B.idx s := by
  constructor
  · intro h
    refine ⟨mem_children_level h, fun s => ?_⟩
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> subst h <;> fin_cases s <;>
      simp [idx, child] <;> omega
  · rintro ⟨hl, hs⟩
    have h0 := hs 0
    have h1 := hs 1
    have h2 := hs 2
    simp only [idx] at h0 h1 h2
    simp only [children, child, List.mem_cons, List.not_mem_nil, or_false, Cube.ext_iff,
      Fin.isValue, Fin.val_zero, Fin.val_one]
    omega

/-- A cube across has the level of `c`, the indices of `c` off axis `t`, and on axis `t` the index
of `c` moved by one toward end `e`. -/
theorem across_idx {c B : Cube} {t : Fin 3} {e : Fin 2} (h : c.across t e = some B) :
    B.l = c.l ∧ (∀ s, s ≠ t → B.idx s = c.idx s) ∧ (e = 1 → B.idx t = c.idx t + 1) ∧
      (e = 0 → B.idx t + 1 = c.idx t) := by
  unfold across at h
  fin_cases t <;> fin_cases e <;> simp only [Fin.isValue, idx] at h
  all_goals split_ifs at h with h1 h2
  all_goals simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals refine ⟨rfl, fun s hs => ?_, fun he => ?_, fun he => ?_⟩
  all_goals first
    | rfl
    | (simp only [idx]; omega)
    | (fin_cases s <;> simp_all [idx])
    | simp_all

theorem across_inj {c c' B : Cube} {t : Fin 3} {e : Fin 2} (h : c.across t e = some B)
    (h' : c'.across t e = some B) : c = c' := by
  obtain ⟨l, s, e1, e0⟩ := across_idx h
  obtain ⟨l', s', e1', e0'⟩ := across_idx h'
  have hidx : ∀ r, c.idx r = c'.idx r := fun r => by
    by_cases hr : r = t
    · subst hr
      fin_cases e
      · have := e0 rfl; have := e0' rfl; omega
      · have := e1 rfl; have := e1' rfl; omega
    · rw [← s r hr, s' r hr]
  exact Cube.ext (by omega) (hidx 0) (hidx 1) (hidx 2)

theorem eq_of_mem_children {A B B' : Cube} (h : A ∈ B.children) (h' : A ∈ B'.children) :
    B = B' := by
  obtain ⟨l, s⟩ := mem_children_iff.1 h
  obtain ⟨l', s'⟩ := mem_children_iff.1 h'
  have hidx : ∀ r, B.idx r = B'.idx r := fun r => by rw [← s r, s' r]
  exact Cube.ext (by omega) (hidx 0) (hidx 1) (hidx 2)

/-- If `c` descends from a strictly coarser `X` and `c.l ≤ D`, the lower corner of `c` lies in
`X`. -/
theorem contains_corner {D : ℕ} {c X : Cube} (hlt : X.l < c.l) (hc : c.l ≤ D)
    (hd : Descends c X) : Contains D X (c.pos D 0) (c.pos D 1) (c.pos D 2) := by
  have hw : 0 < c.w D := Nat.two_pow_pos _
  have hm : 0 < 2 ^ (c.l - X.l) := Nat.two_pow_pos _
  have hXw : X.w D = 2 ^ (c.l - X.l) * c.w D := by
    simp only [w, ← pow_add]; congr 1; omega
  have key : ∀ s, X.pos D s ≤ c.pos D s ∧ c.pos D s < X.pos D s + X.w D := fun s => by
    simp only [pos, hXw, ← hd s]
    have h1 := Nat.div_mul_le_self (c.idx s) (2 ^ (c.l - X.l))
    have h2 := Nat.lt_div_mul_add (a := c.idx s) hm
    constructor
    · calc c.idx s / 2 ^ (c.l - X.l) * (2 ^ (c.l - X.l) * c.w D)
          = c.idx s / 2 ^ (c.l - X.l) * 2 ^ (c.l - X.l) * c.w D := by ring
        _ ≤ c.idx s * c.w D := Nat.mul_le_mul_right _ h1
    · calc c.idx s * c.w D
          < (c.idx s / 2 ^ (c.l - X.l) * 2 ^ (c.l - X.l) + 2 ^ (c.l - X.l)) * c.w D :=
            Nat.mul_lt_mul_of_pos_right h2 hw
        _ = _ := by ring
  exact ⟨key 0, key 1, key 2⟩

/-- A tiling is `Unnested`: a member descending from a strictly coarser member would put the lower
corner of the finer one in two members. -/
theorem unnested_of_tiles {D : ℕ} {L : List Cube} (ht : Tiles D L) : Unnested L := by
  intro X hX c hc hlt hd
  obtain ⟨hl, hi, hj, hk⟩ := ht.1 c hc
  have hw : 0 < c.w D := Nat.two_pow_pos _
  have hpos : ∀ x : ℕ, x < 2 ^ c.l → x * c.w D < 2 ^ D := by
    intro x hx
    have : x * c.w D < 2 ^ c.l * 2 ^ (D - c.l) := Nat.mul_lt_mul_of_pos_right hx hw
    rwa [← pow_add, Nat.add_sub_cancel' hl] at this
  have hin : Contains D c (c.pos D 0) (c.pos D 1) (c.pos D 2) := by
    simp only [Contains]; omega
  have hinX := contains_corner (D := D) hlt hl hd
  let P : Cube → Bool := fun d => decide (Contains D d (c.pos D 0) (c.pos D 1) (c.pos D 2))
  have h1 : (L.filter P).length = 1 :=
    ht.2 _ (show c.pos D 0 < 2 ^ D from hpos _ hi) _ (show c.pos D 1 < 2 ^ D from hpos _ hj) _
      (show c.pos D 2 < 2 ^ D from hpos _ hk)
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 h1
  have hcy : c ∈ L.filter P := List.mem_filter.2 ⟨hc, by simpa [P] using hin⟩
  have hXy : X ∈ L.filter P := List.mem_filter.2 ⟨hX, by simpa [P] using hinX⟩
  rw [hy, List.mem_singleton] at hcy hXy
  have := congrArg Cube.l (hcy.trans hXy.symm)
  omega

theorem mem_charts {L : List Cube} {p : Cube × Fin 3 × Fin 2} (h : p ∈ charts L) :
    Chart L p.1 p.2.1 p.2.2 :=
  of_decide_eq_true (List.mem_filter.1 h).2

theorem charts_nodup {L : List Cube} (h : L.Nodup) : (charts L).Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.2 ⟨fun K _ => ?_, ?_⟩)
  · exact (show sides.Nodup by decide).map fun a b e => (Prod.ext_iff.1 e).2
  · refine h.imp fun {K K'} hne => ?_
    refine List.disjoint_left.2 fun {x} hx hx' => hne ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s', -, e⟩ := List.mem_map.1 hx'
    exact (Prod.ext_iff.1 e).1.symm

/-- The direction of a chart `p` counted at `A`: its face when `A` is the coarse cell, otherwise
the face of the cube across toward the coarse cell. -/
def chartDir (A : Cube) (p : Cube × Fin 3 × Fin 2) : Fin 3 × Fin 2 :=
  if p.1 = A then p.2 else (p.2.1, 1 - p.2.2)

/-- On an `Unnested` list, `A` cannot be the coarse cell of a chart across its face `(t, e)` while
its parent `B` is the cube across face `(t, 1 - e)` of the coarse cell `K` of another chart. -/
theorem chart_conflict {L : List Cube} (hu : Unnested L) {A K B : Cube} {t : Fin 3} {e : Fin 2}
    (hA : Chart L A t e) (hK : Chart L K t (1 - e)) (hB : K.across t (1 - e) = some B)
    (hAB : A ∈ B.children) : False := by
  obtain ⟨hKL, B₀, hB₀, hkids⟩ := hK
  rw [hB] at hB₀
  cases hB₀
  obtain ⟨-, B', hB', hkids'⟩ := hA
  set c := B'.child 0 0 0
  have hcL : c ∈ L := hkids' c (by simp [c, children])
  obtain ⟨hB'l, hB's, hB'1, hB'0⟩ := across_idx hB'
  obtain ⟨hBl, hBs, hB1, hB0⟩ := across_idx hB
  obtain ⟨hAl, hAs⟩ := mem_children_iff.1 hAB
  have hcl : c.l = B'.l + 1 := rfl
  have hcs : ∀ s, c.idx s = 2 * B'.idx s := fun s => by
    rw [idx_child]; fin_cases s <;> rfl
  by_cases hcase : B'.idx t / 2 = B.idx t
  · have hB'mem : B' ∈ B.children := mem_children_iff.2 ⟨by omega, fun s => by
      by_cases hs : s = t
      · subst hs; exact hcase
      · rw [hB's s hs]; exact hAs s⟩
    refine hu B' (hkids B' hB'mem) c hcL (by omega) fun s => ?_
    rw [hcl, Nat.add_sub_cancel_left, pow_one, hcs s]
    omega
  · refine hu K hKL c hcL (by omega) fun s => ?_
    rw [show c.l - K.l = 2 by omega, hcs s]
    by_cases hs : s = t
    · subst hs
      have hA2 := hAs s
      fin_cases e
      · have h0 := hB'0 rfl
        have h1 := hB1 (by decide)
        simp only [Fin.isValue] at *
        omega
      · have h1 := hB'1 rfl
        have h0 := hB0 (by decide)
        simp only [Fin.isValue] at *
        omega
    · rw [hB's s hs, ← hBs s hs, ← hAs s]
      omega

/-- On every leaf list without repeats in which no member descends from a strictly coarser member,
every cube lies in at most six charts. -/
theorem multiplicity_le_six_of_unnested {L : List Cube} (hnd : L.Nodup) (hu : Unnested L)
    (A : Cube) : multiplicity L A ≤ 6 := by
  classical
  set q : Cube × Fin 3 × Fin 2 → Bool := fun p =>
    decide (A = p.1 ∨ ∃ B, p.1.across p.2.1 p.2.2 = some B ∧ A ∈ B.children)
  set S := (charts L).filter q
  have hS : S.Nodup := (charts_nodup hnd).filter _
  have hlen : multiplicity L A = S.length := List.countP_eq_length_filter
  have hmem : ∀ p ∈ S, Chart L p.1 p.2.1 p.2.2 ∧
      (A = p.1 ∨ ∃ B, p.1.across p.2.1 p.2.2 = some B ∧ A ∈ B.children) := fun p hp =>
    ⟨mem_charts (List.mem_filter.1 hp).1, of_decide_eq_true (List.mem_filter.1 hp).2⟩
  have inj : Set.InjOn (chartDir A) ↑S.toFinset := by
    rintro ⟨K, t, e⟩ hp ⟨K', t', e'⟩ hp' hdir
    obtain ⟨hc, hq⟩ := hmem _ (List.mem_toFinset.1 hp)
    obtain ⟨hc', hq'⟩ := hmem _ (List.mem_toFinset.1 hp')
    simp only at hc hq hc' hq'
    simp only [chartDir] at hdir
    by_cases hK : K = A <;> by_cases hK' : K' = A <;> simp only [hK, hK', if_true, if_false]
      at hdir
    · subst hK hK'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdir
      rfl
    · obtain ⟨rfl, he⟩ := Prod.mk.inj hdir
      obtain ⟨B, hB, hAB⟩ := hq'.resolve_left (Ne.symm hK')
      have he' : e' = 1 - e := by subst he; fin_cases e' <;> rfl
      subst hK he'
      exact (chart_conflict hu hc hc' hB hAB).elim
    · obtain ⟨rfl, he⟩ := Prod.mk.inj hdir
      obtain ⟨B, hB, hAB⟩ := hq.resolve_left (Ne.symm hK)
      have he' : e = 1 - e' := by rw [← he]; fin_cases e <;> rfl
      subst hK' he'
      exact (chart_conflict hu hc' hc hB hAB).elim
    · obtain ⟨rfl, he⟩ := Prod.mk.inj hdir
      have hee : e = e' := by fin_cases e <;> fin_cases e' <;> simp_all
      subst hee
      obtain ⟨B, hB, hAB⟩ := hq.resolve_left (Ne.symm hK)
      obtain ⟨B', hB', hAB'⟩ := hq'.resolve_left (Ne.symm hK')
      have := eq_of_mem_children hAB hAB'
      subst this
      rw [across_inj hB hB']
  rw [hlen, ← List.toFinset_card_of_nodup hS]
  calc S.toFinset.card ≤ (Finset.univ : Finset (Fin 3 × Fin 2)).card :=
        Finset.card_le_card_of_injOn (chartDir A) (fun _ _ => Finset.mem_univ _) inj
    _ = 6 := rfl

/-- On every tiling, every cube lies in at most six charts. -/
theorem multiplicity_le_six {D : ℕ} {L : List Cube} (ht : Tiles D L) (A : Cube) :
    multiplicity L A ≤ 6 :=
  multiplicity_le_six_of_unnested (DualGap.tiles_nodup ht) (unnested_of_tiles ht) A

/-! ## Controls -/

/-- `isolatedMesh` listed twice. -/
def repeatedMesh : List Cube := isolatedMesh ++ isolatedMesh

/-- Repeats break the bound: `repeatedMesh` is `Unnested`, not duplicate free, and its cube
`(3,2,2,2)` lies in twelve charts. -/
theorem repeatedMesh_spec : ¬ repeatedMesh.Nodup ∧ Unnested repeatedMesh ∧
    multiplicity repeatedMesh ⟨3, 2, 2, 2⟩ = 12 := by
  decide +kernel

/-- Level one, the children of `(1,0,0,0)`, and the children of the six level-two cubes across
the faces of its child `(2,1,1,1)`, three of them inside the member `(1,1,0,0)`, `(1,0,1,0)` or
`(1,0,0,1)` and three among the children of `(1,0,0,0)`. -/
def nestedMesh : List Cube :=
  uniform 1 ++ (⟨1, 0, 0, 0⟩ : Cube).children ++
    ([⟨2, 2, 1, 1⟩, ⟨2, 1, 2, 1⟩, ⟨2, 1, 1, 2⟩, ⟨2, 0, 1, 1⟩, ⟨2, 1, 0, 1⟩, ⟨2, 1, 1, 0⟩] :
      List Cube).flatMap Cube.children

/-- Nesting breaks the bound: `nestedMesh` has `64` members and no repeats, is not `Unnested`,
and its cube `(2,1,1,1)` lies in nine charts. -/
theorem nestedMesh_spec : nestedMesh.length = 64 ∧ nestedMesh.Nodup ∧ ¬ Unnested nestedMesh ∧
    multiplicity nestedMesh ⟨2, 1, 1, 1⟩ = 9 := by
  decide +kernel

/-- The uniform level-two grid with the interior cube `(2,1,1,1)` refined. -/
def isolatedInteriorMesh : List Cube := refine (uniform 2) ⟨2, 1, 1, 1⟩

/-- `isolatedInteriorMesh` has `71` leaves, satisfies `Tiles 3` and `Balanced 3 0`, and its cube
`(3,2,2,2)` lies in six charts, so `multiplicity_le_six` is attained on a vertex-balanced
tiling. -/
theorem isolatedInteriorMesh_spec : isolatedInteriorMesh.length = 71 ∧
    Tiles 3 isolatedInteriorMesh ∧ Balanced 3 0 isolatedInteriorMesh ∧
    multiplicity isolatedInteriorMesh ⟨3, 2, 2, 2⟩ = 6 := by
  decide +kernel

end Navier.HangingFaceFlux.NineCell.Octree
