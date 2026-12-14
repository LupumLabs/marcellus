import Navier.HangingFaceFluxSource.RT0Mesh.Kernel
import Navier.HangingFaceFlux.Quadtree.DualGap

/-! Accepted mesh certificates decoded to the rational fields of `Quadtree.DualGap`.

Candidate and target faces decode over a word scale `S`, potentials and traces over
`12 · 2^D · S`, and the energy and gap numerators over `144 · 4^D · S²`. The statements hold for
every nonzero `S`, the documented `RT0_WORD_SCALE` = `2^16` among them. On a certified input whose
claims are the side adjacency of `Mesh.lean` among its cells (`ClaimsGeometric`) and whose cells
are distinct, an accepted certificate decodes to a strongly tied candidate, a strong dual, and
numerators equal to `energy` and `gap` of `Quadtree.DualGap`. `energy_sub_gap_le_of_strong` then
bounds the decoded energy minus gap by the mismatch of every strongly tied field with the decoded
candidate's data (`SameData`). -/

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Navier.HangingFaceFluxSource.RT0Mesh

open NavierRt0RepairSource
open Navier.HangingFaceFlux.Quadtree (Field energy side meanSq Strong SameData squareIncidence
  overlapUnits carried Incidence opposite)
open Navier.HangingFaceFlux.Quadtree.DualGap (Dual gap leafGap dualSlot traceFlux invForm
  StrongDual)

/-! ## Geometry of the claimed neighbours -/

theorem seg_inner {a w b v : ℕ} (h1 : b ≤ a) (h2 : a + w ≤ b + v) :
    min (a + w) (b + v) - max a b = w := by
  rw [min_eq_left h2, max_eq_left h1]; omega

theorem seg_outer {a w b v : ℕ} (h1 : a ≤ b) (h2 : b + v ≤ a + w) :
    min (a + w) (b + v) - max a b = v := by
  rw [min_eq_right h2, max_eq_right h1]; omega

theorem half_block (j w : ℕ) : j / 2 * (2 * w) ≤ j * w ∧ j * w + w ≤ j / 2 * (2 * w) + 2 * w := by
  have h1 : 2 * (j / 2) ≤ j := Nat.mul_div_le j 2
  have h2 : j + 1 ≤ 2 * (j / 2) + 2 := by omega
  constructor
  · calc j / 2 * (2 * w) = (2 * (j / 2)) * w := by ring
      _ ≤ j * w := Nat.mul_le_mul_right w h1
  · calc j * w + w = (j + 1) * w := by ring
      _ ≤ (2 * (j / 2) + 2) * w := Nat.mul_le_mul_right w h2
      _ = j / 2 * (2 * w) + 2 * w := by ring

theorem width_succ {D l : ℕ} (h : l + 1 ≤ D) : 2 ^ (D - l) = 2 * 2 ^ (D - (l + 1)) := by
  rw [show D - l = D - (l + 1) + 1 by omega, pow_succ]; ring

/-- The tangential overlap (`overlapUnits`) of side `s` of `K` with the same-level square across is
the width of `K`. -/
theorem overlap_across {D : ℕ} {K B : QCell} {s : QSide} (h : K.across s = some B) :
    overlapUnits D K s B = K.w D := by
  obtain ⟨hl, -, -, -, -, hs⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec h
  have hw : B.w D = K.w D := by simp only [Navier.HangingFaceFlux.Quadtree.Cell.w, hl]
  cases s <;> dsimp only at hs <;>
    simp only [overlapUnits, Navier.HangingFaceFlux.Quadtree.Cell.x0,
      Navier.HangingFaceFlux.Quadtree.Cell.y0, hw, hs.1, hs.2, min_self, max_self,
      Nat.add_sub_cancel_left]

/-- The tangential overlap of side `s` of `K` with the parent of the square across is the width of
`K`. This is an identity of overlap lengths only: that parent need not meet the side, for it may
contain `K`. -/
theorem overlap_parent {D : ℕ} {K B : QCell} {s : QSide} (h : K.across s = some B) (hB : 0 < B.l)
    (hD : K.l ≤ D) : overlapUnits D K s ⟨B.l - 1, B.i / 2, B.j / 2⟩ = K.w D := by
  obtain ⟨hl, -, -, -, -, hs⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec h
  have hw : (⟨B.l - 1, B.i / 2, B.j / 2⟩ : QCell).w D = 2 * K.w D := by
    simp only [Navier.HangingFaceFlux.Quadtree.Cell.w]
    rw [show D - (B.l - 1) = D - K.l + 1 by omega, pow_succ]; ring
  have bi := half_block B.i (K.w D)
  have bj := half_block B.j (K.w D)
  cases s <;> dsimp only at hs <;>
    simp only [overlapUnits, Navier.HangingFaceFlux.Quadtree.Cell.x0,
      Navier.HangingFaceFlux.Quadtree.Cell.y0, hw]
  · simp only [hs.2] at bj ⊢; exact seg_inner bj.1 bj.2
  · simp only [hs.2] at bj ⊢; exact seg_inner bj.1 bj.2
  · simp only [hs.1] at bi ⊢; exact seg_inner bi.1 bi.2
  · simp only [hs.1] at bi ⊢; exact seg_inner bi.1 bi.2

/-- The tangential overlap of side `s` of `K` with each child of the square across that faces the
side is half the width of `K`. -/
theorem overlap_child {D : ℕ} {K B : QCell} {s : QSide} (h : K.across s = some B)
    (hD : K.l + 1 ≤ D) {a b : Fin 2}
    (hab : (a, b) = (facing s).1 ∨ (a, b) = (facing s).2) :
    overlapUnits D K s (B.child a b) = 2 ^ (D - (K.l + 1)) := by
  obtain ⟨hl, -, -, -, -, hs⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec h
  have hK : K.w D = 2 * 2 ^ (D - (K.l + 1)) := width_succ hD
  have hc : ∀ a b : Fin 2, (B.child a b).w D = 2 ^ (D - (K.l + 1)) := fun a b => by
    simp only [Navier.HangingFaceFlux.Quadtree.Cell.w, Navier.HangingFaceFlux.Quadtree.Cell.child,
      hl]
  cases s <;> dsimp only at hs <;> simp only [facing, Prod.mk.injEq] at hab <;>
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [overlapUnits, Navier.HangingFaceFlux.Quadtree.Cell.x0,
      Navier.HangingFaceFlux.Quadtree.Cell.y0] <;>
    rw [hK, hc] <;>
    simp only [Navier.HangingFaceFlux.Quadtree.Cell.child, Fin.val_zero, Fin.val_one, hs.1,
      hs.2] <;>
    exact seg_outer (by nlinarith) (by nlinarith)

/-! ## Decoding -/

/-- The leaf cells below the length, in list order. -/
def cells (input : Input) : List QCell :=
  (List.range input.len.val).map fun k => cellOf (leafAt input k).cell

/-- The position of a cell in `cells`. -/
def idx (input : Input) (c : QCell) : ℕ := (cells input).idxOf c

def ofSide : QSide → Side
  | .west => .West | .east => .East | .south => .South | .north => .North

@[simp] theorem ofSide_toSide (s : Side) : ofSide (toSide s) = s := by cases s <;> rfl
@[simp] theorem toSide_ofSide (s : QSide) : toSide (ofSide s) = s := by cases s <;> rfl

theorem opposite_toSide (s : Side) : opposite (toSide s) = toSide (opp s) := by cases s <;> rfl

theorem sgn_toSide (s : Side) :
    Navier.HangingFaceFlux.Quadtree.sgn (toSide s) = (sgn s : ℚ) := by
  cases s <;> simp [sgn, toSide, Navier.HangingFaceFlux.Quadtree.sgn]

/-- Face words over `S`. Only the values on `cells input` enter the results below; off the mesh
`idx` is the length of `cells input`, and the decoder reads that entry of `f`. -/
def facesField (input : Input) (S : ℚ) (f : ℕ → leaf.Rt0Faces) : Field :=
  fun c s => (faceOf (f (idx input c)) (ofSide s) : ℚ) / S

/-- The candidate over `S`. -/
def candidateField (input : Input) (r : Request) (S : ℚ) : Field :=
  facesField input S (candidateAt r)

/-- The target over `S`. -/
def targetField (input : Input) (r : Request) (S : ℚ) : Field :=
  facesField input S fun k => (problemAt r k).target

/-- Potentials and traces over `12 · 2^D · S`. As for `facesField`, only the values on
`cells input` enter the results below. -/
def dualOf (input : Input) (r : Request) (S : ℚ) : Dual where
  potential c := ((dualAt r (idx input c)).potential.val : ℚ) / (12 * 2 ^ input.depth.val * S)
  trace c s :=
    (traceOf (dualAt r (idx input c)).trace (ofSide s) : ℚ) / (12 * 2 ^ input.depth.val * S)

/-- The denominator `144 · 4^D · S²` of the energy and gap numerators. -/
def denominator (input : Input) (S : ℚ) : ℚ := 144 * 4 ^ input.depth.val * S ^ 2

/-- The cells a claim names. -/
def claimedCells (input : Input) (k : ℕ) (s : Side) : List QCell :=
  match claimOf (leafAt input k).sides s with
  | .Exterior => []
  | .Equal m => [cellOf (leafAt input m.val).cell]
  | .Coarser m => [cellOf (leafAt input m.val).cell]
  | .Finer f g => [cellOf (leafAt input f.val).cell, cellOf (leafAt input g.val).cell]

/-- On every side of every leaf, the cells of `cells` meeting it are the claimed cells. -/
def ClaimsGeometric (input : Input) : Prop :=
  ∀ k < input.len.val, ∀ s, ∀ M ∈ cells input,
    Navier.HangingFaceFlux.Quadtree.Cell.SideAdj input.depth.val (cellOf (leafAt input k).cell)
      (toSide s) M ↔ M ∈ claimedCells input k s

theorem length_cells (input : Input) : (cells input).length = input.len.val := by simp [cells]

theorem mem_cells {input : Input} {c : QCell} :
    c ∈ cells input ↔ ∃ k < input.len.val, cellOf (leafAt input k).cell = c := by
  simp [cells]

theorem cell_mem {input : Input} {k : ℕ} (hk : k < input.len.val) :
    cellOf (leafAt input k).cell ∈ cells input := mem_cells.2 ⟨k, hk, rfl⟩

theorem idx_cell {input : Input} (hnd : (cells input).Nodup) {k : ℕ} (hk : k < input.len.val) :
    idx input (cellOf (leafAt input k).cell) = k := by
  have h := hnd.idxOf_getElem k (by rw [length_cells]; exact hk)
  unfold idx
  simpa [cells] using h

section Fields

variable {input : Input} {r : Request} {S : ℚ}

theorem candidate_at (hnd : (cells input).Nodup) {k : ℕ} (hk : k < input.len.val) (s : Side) :
    candidateField input r S (cellOf (leafAt input k).cell) (toSide s) =
      (faceOf (candidateAt r k) s : ℚ) / S := by
  simp [candidateField, facesField, idx_cell hnd hk]

theorem target_at (hnd : (cells input).Nodup) {k : ℕ} (hk : k < input.len.val) (s : Side) :
    targetField input r S (cellOf (leafAt input k).cell) (toSide s) =
      (faceOf (problemAt r k).target s : ℚ) / S := by
  simp [targetField, facesField, idx_cell hnd hk]

theorem potential_at (hnd : (cells input).Nodup) {k : ℕ} (hk : k < input.len.val) :
    (dualOf input r S).potential (cellOf (leafAt input k).cell) =
      ((dualAt r k).potential.val : ℚ) / (12 * 2 ^ input.depth.val * S) := by
  simp [dualOf, idx_cell hnd hk]

theorem trace_at (hnd : (cells input).Nodup) {k : ℕ} (hk : k < input.len.val) (s : Side) :
    (dualOf input r S).trace (cellOf (leafAt input k).cell) (toSide s) =
      (traceOf (dualAt r k).trace s : ℚ) / (12 * 2 ^ input.depth.val * S) := by
  simp [dualOf, idx_cell hnd hk]

end Fields

/-- Every cell of `cells` is a leaf cell, and every side is the image of a word side. -/
theorem leaf_of_mem {input : Input} {K : QCell} (hK : K ∈ cells input) :
    ∃ k < input.len.val, cellOf (leafAt input k).cell = K := mem_cells.1 hK

/-! ## Strong candidate and strong dual -/

/-- What a valid claim names: a leaf below the length of the stated level. -/
theorem claimed_cases {input : Input} {k : ℕ} {s : Side} (hv : SideValid input k s)
    {M : QCell} (hM : M ∈ claimedCells input k s) :
    (∃ m : U16, claimOf (leafAt input k).sides s = .Equal m ∧ m.val < input.len.val ∧
        cellOf (leafAt input m.val).cell = M ∧ M.l = (cellOf (leafAt input k).cell).l) ∨
      (∃ m : U16, claimOf (leafAt input k).sides s = .Coarser m ∧ m.val < input.len.val ∧
        cellOf (leafAt input m.val).cell = M ∧ M.l + 1 = (cellOf (leafAt input k).cell).l) ∨
      (∃ f g : U16, claimOf (leafAt input k).sides s = .Finer f g ∧
        M.l = (cellOf (leafAt input k).cell).l + 1 ∧
        ((f.val < input.len.val ∧ cellOf (leafAt input f.val).cell = M) ∨
          (g.val < input.len.val ∧ cellOf (leafAt input g.val).cell = M))) := by
  unfold SideValid at hv
  unfold claimedCells at hM
  revert hv hM
  generalize claimOf (leafAt input k).sides s = c
  intro hv hM
  rcases c with _ | m | m | ⟨f, g⟩ <;> simp only [ClaimHolds, LeafHas, List.mem_cons,
    List.not_mem_nil, or_false] at hv hM
  · obtain ⟨B, hB, hm, hc⟩ := hv
    obtain ⟨hl, -⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    exact Or.inl ⟨m, rfl, hm, hM.symm, by rw [hM, hc, hl]⟩
  · obtain ⟨B, hB, h0, hm, hc⟩ := hv
    obtain ⟨hl, -⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    refine Or.inr (Or.inl ⟨m, rfl, hm, hM.symm, ?_⟩)
    rw [hM, hc]; dsimp only; omega
  · obtain ⟨B, hB, ⟨hf, hcf⟩, ⟨hg, hcg⟩⟩ := hv
    obtain ⟨hl, -⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    refine Or.inr (Or.inr ⟨f, g, rfl, ?_, ?_⟩)
    · rcases hM with hM | hM
      · rw [hM, hcf]; simp only [Navier.HangingFaceFlux.Quadtree.Cell.child]; omega
      · rw [hM, hcg]; simp only [Navier.HangingFaceFlux.Quadtree.Cell.child]; omega
    · rcases hM with hM | hM
      · exact Or.inl ⟨hf, hM.symm⟩
      · exact Or.inr ⟨hg, hM.symm⟩

/-- On a certified input with geometric claims and distinct cells, an admitted candidate decodes
to a strongly tied field. -/
theorem strong_candidate {input : Input} {r : Request} (S : ℚ) (hc : Certified input)
    (hg : ClaimsGeometric input) (hnd : (cells input).Nodup) (hadm : AdmOK input r) :
    Strong input.depth.val (cells input) (candidateField input r S) := by
  intro K hK M hM s ha
  obtain ⟨k, hk, rfl⟩ := leaf_of_mem hK
  rw [← toSide_ofSide s] at ha ⊢
  set t := ofSide s
  have hcl := (hg k hk t M hM).1 ha
  rw [opposite_toSide, candidate_at hnd hk]
  have hv := hc.claims k hk t
  have hs := (hadm k hk).2 t
  unfold SideAdmitted at hs
  rcases claimed_cases hv hcl with ⟨m, he, hm, rfl, -⟩ | ⟨m, he, hm, rfl, -⟩ |
      ⟨f, g, he, -, ⟨hf, rfl⟩ | ⟨hg', rfl⟩⟩
  · rw [he] at hs; dsimp only at hs; rw [candidate_at hnd hm, hs]
  · rw [he] at hs; dsimp only at hs; rw [candidate_at hnd hm, hs]
  · rw [he] at hs; dsimp only at hs; rw [candidate_at hnd hf, hs.1]
  · rw [he] at hs; dsimp only at hs; rw [candidate_at hnd hg', hs.2]

/-- On a certified input with geometric claims and distinct cells, a canonical dual decodes to a
strong dual. -/
theorem strong_dual {input : Input} {r : Request} (S : ℚ) (hc : Certified input)
    (hg : ClaimsGeometric input) (hnd : (cells input).Nodup) (hdual : DualOK input r) :
    StrongDual input.depth.val (cells input) (dualOf input r S) := by
  intro K hK M hM s ha hl
  rw [List.mem_toFinset] at hK hM
  obtain ⟨k, hk, rfl⟩ := leaf_of_mem hK
  rw [← toSide_ofSide s] at ha ⊢
  set t := ofSide s
  have hcl := (hg k hk t M hM).1 ha
  rw [opposite_toSide, trace_at hnd hk]
  have hv := hc.claims k hk t
  have hs := (hdual k hk) t
  unfold SideDualCanonical at hs
  rcases claimed_cases hv hcl with ⟨m, he, hm, rfl, -⟩ | ⟨m, he, hm, rfl, hl'⟩ |
      ⟨f, g, he, hl', -⟩
  · rw [he] at hs
    dsimp only at hs
    rw [trace_at hnd hm, hs]
  · omega
  · omega

/-! ## Integrated traces -/

/-- The ratio of the finest-grid width of a cell of level at most `D` to `2^D` is its side. -/
theorem width_div {D : ℕ} {K : QCell} (hKD : K.l ≤ D) : ((K.w D : ℕ) : ℚ) / 2 ^ D = side K := by
  unfold side Navier.HangingFaceFlux.Quadtree.Cell.w
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [one_mul, ← pow_add, Nat.sub_add_cancel hKD]

theorem half_width_div {D : ℕ} {K : QCell} (hKD : K.l + 1 ≤ D) :
    ((2 ^ (D - (K.l + 1)) : ℕ) : ℚ) / 2 ^ D = side K / 2 := by
  unfold side
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [one_mul, show (2 : ℚ) ^ D = 2 ^ (D - (K.l + 1)) * 2 ^ (K.l + 1) by
    rw [← pow_add, Nat.sub_add_cancel hKD], pow_succ]

/-- Twice the integrated trace word: the leaf's own trace twice, or the two finer traces. -/
theorem traceFlux_eq {input : Input} {r : Request} {S : ℚ} (hS : S ≠ 0) (hc : Certified input)
    (hg : ClaimsGeometric input) (hnd : (cells input).Nodup) {k : ℕ} (hk : k < input.len.val)
    (s : Side) :
    traceFlux (squareIncidence input.depth.val) (cells input).toFinset (dualOf input r S).trace
        (cellOf (leafAt input k).cell) (toSide s) =
      side (cellOf (leafAt input k).cell) * carriedOf input r k s /
        (2 * (12 * 2 ^ input.depth.val * S)) := by
  have hKD : (cellOf (leafAt input k).cell).l ≤ input.depth.val := (hc.range k hk).1
  have hv := hc.claims k hk s
  unfold SideValid at hv
  have hgs := hg k hk s
  unfold claimedCells at hgs
  have htk := trace_at (r := r) (S := S) hnd hk s
  have hT : (12 * 2 ^ input.depth.val * S : ℚ) ≠ 0 := by positivity
  unfold carriedOf
  generalize claimOf (leafAt input k).sides s = c at hv hgs ⊢
  generalize cellOf (leafAt input k).cell = K at hKD hv hgs htk ⊢
  have hside := width_div hKD
  -- On a non-boundary side the sum runs over the claimed cells.
  have hsum : ∀ (T : Finset QCell), (∀ M, M ∈ (cells input).toFinset ∧
      (squareIncidence input.depth.val).adj K (toSide s) M ↔ M ∈ T) →
      (∑ M ∈ (cells input).toFinset, if (squareIncidence input.depth.val).adj K (toSide s) M then
        (squareIncidence input.depth.val).ovl K (toSide s) M *
          carried (dualOf input r S).trace K (toSide s) M else 0) =
      ∑ M ∈ T, (squareIncidence input.depth.val).ovl K (toSide s) M *
          carried (dualOf input r S).trace K (toSide s) M := by
    intro T hT'
    rw [← Finset.sum_filter]
    congr 1
    ext M
    rw [Finset.mem_filter]
    exact hT' M
  unfold traceFlux
  rcases c with _ | m | m | ⟨f, g⟩ <;> simp only [ClaimHolds, LeafHas, List.mem_cons,
    List.not_mem_nil, or_false] at hv hgs ⊢
  · -- Exterior: the side meets no cell.
    have hb : (squareIncidence input.depth.val).Boundary (cells input).toFinset K (toSide s) := by
      intro M hM ha
      exact (hgs M (List.mem_toFinset.1 hM)).1 ha
    rw [if_pos hb, htk]
    push_cast
    field_simp
  · obtain ⟨B, hB, hm, hcm⟩ := hv
    have hMc := cell_mem (input := input) hm
    have hnb : ¬ (squareIncidence input.depth.val).Boundary (cells input).toFinset K (toSide s) :=
      fun hb => hb _ (List.mem_toFinset.2 hMc) ((hgs _ hMc).2 rfl)
    rw [if_neg hnb, hsum {cellOf (leafAt input m.val).cell} (fun M => by
      rw [List.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun ⟨hM, ha⟩ => (hgs M hM).1 ha, fun h => h ▸ ⟨hMc, (hgs _ hMc).2 rfl⟩⟩),
      Finset.sum_singleton]
    obtain ⟨hl, -⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    have hov : (squareIncidence input.depth.val).ovl K (toSide s)
        (cellOf (leafAt input m.val).cell) = side K := by
      show ((overlapUnits _ K (toSide s) _ : ℕ) : ℚ) / 2 ^ _ = side K
      rw [hcm, overlap_across hB, hside]
    have hle : (cellOf (leafAt input m.val).cell).l ≤ K.l := by rw [hcm, hl]
    rw [hov, carried, if_pos hle, htk]
    push_cast
    field_simp
  · obtain ⟨B, hB, h0, hm, hcm⟩ := hv
    have hMc := cell_mem (input := input) hm
    have hnb : ¬ (squareIncidence input.depth.val).Boundary (cells input).toFinset K (toSide s) :=
      fun hb => hb _ (List.mem_toFinset.2 hMc) ((hgs _ hMc).2 rfl)
    rw [if_neg hnb, hsum {cellOf (leafAt input m.val).cell} (fun M => by
      rw [List.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun ⟨hM, ha⟩ => (hgs M hM).1 ha, fun h => h ▸ ⟨hMc, (hgs _ hMc).2 rfl⟩⟩),
      Finset.sum_singleton]
    obtain ⟨hl, -⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    have hov : (squareIncidence input.depth.val).ovl K (toSide s)
        (cellOf (leafAt input m.val).cell) = side K := by
      show ((overlapUnits _ K (toSide s) _ : ℕ) : ℚ) / 2 ^ _ = side K
      rw [hcm, overlap_parent hB h0 hKD, hside]
    have hle : (cellOf (leafAt input m.val).cell).l ≤ K.l := by rw [hcm]; dsimp only; omega
    rw [hov, carried, if_pos hle, htk]
    push_cast
    field_simp
  · obtain ⟨B, hB, ⟨hf, hcf⟩, ⟨hg', hcg⟩⟩ := hv
    have hfc := cell_mem (input := input) hf
    have hgc := cell_mem (input := input) hg'
    obtain ⟨hl, -⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec hB
    have hfD : K.l + 1 ≤ input.depth.val := by
      have := (hc.range _ hf).1
      rw [hcf] at this
      simpa [Navier.HangingFaceFlux.Quadtree.Cell.child, hl] using this
    have hne : cellOf (leafAt input f.val).cell ≠ cellOf (leafAt input g.val).cell := by
      rw [hcf, hcg]
      intro he
      have := Navier.HangingFaceFlux.Quadtree.Cell.child_injective he
      cases s <;> simp [facing, toSide] at this
    have hnb : ¬ (squareIncidence input.depth.val).Boundary (cells input).toFinset K (toSide s) :=
      fun hb => hb _ (List.mem_toFinset.2 hfc) ((hgs _ hfc).2 (Or.inl rfl))
    rw [if_neg hnb, hsum {cellOf (leafAt input f.val).cell, cellOf (leafAt input g.val).cell}
      (fun M => by
        rw [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hM, ha⟩ => (hgs M hM).1 ha, fun h => by
          rcases h with rfl | rfl
          · exact ⟨hfc, (hgs _ hfc).2 (Or.inl rfl)⟩
          · exact ⟨hgc, (hgs _ hgc).2 (Or.inr rfl)⟩⟩),
      Finset.sum_pair hne]
    have hovf : (squareIncidence input.depth.val).ovl K (toSide s)
        (cellOf (leafAt input f.val).cell) = side K / 2 := by
      show ((overlapUnits _ K (toSide s) _ : ℕ) : ℚ) / 2 ^ _ = side K / 2
      rw [hcf, overlap_child hB hfD (Or.inl rfl), half_width_div hfD]
    have hovg : (squareIncidence input.depth.val).ovl K (toSide s)
        (cellOf (leafAt input g.val).cell) = side K / 2 := by
      show ((overlapUnits _ K (toSide s) _ : ℕ) : ℚ) / 2 ^ _ = side K / 2
      rw [hcg, overlap_child hB hfD (Or.inr rfl), half_width_div hfD]
    have hlf : ¬ (cellOf (leafAt input f.val).cell).l ≤ K.l := by
      rw [hcf]; simp [Navier.HangingFaceFlux.Quadtree.Cell.child, hl]
    have hlg : ¬ (cellOf (leafAt input g.val).cell).l ≤ K.l := by
      rw [hcg]; simp [Navier.HangingFaceFlux.Quadtree.Cell.child, hl]
    rw [hovf, hovg, carried, carried, if_neg hlf, if_neg hlg, opposite_toSide, trace_at hnd hf,
      trace_at hnd hg']
    push_cast
    field_simp

/-! ## Residuals, leaf gaps and leaf energies -/

/-- `2^(D − l) · 2^l = 2^D` for a leaf of level at most `D`. -/
theorem pow_height {input : Input} {k : ℕ}
    (hl : (leafAt input k).cell.level.val ≤ input.depth.val) :
    (2 : ℚ) ^ heightOf input k * 2 ^ (cellOf (leafAt input k).cell).l = 2 ^ input.depth.val := by
  rw [← pow_add, heightOf, cellOf]
  dsimp only
  rw [Nat.sub_add_cancel hl]

theorem four_pow (n : ℕ) : (4 : ℚ) ^ n = (2 ^ n) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- The decoded residual is `side · ρ / (24 · 2^D · S)` with `ρ` the residual word. -/
theorem residual_eq {input : Input} {r : Request} {S : ℚ} (hS : S ≠ 0) (hc : Certified input)
    (hg : ClaimsGeometric input) (hnd : (cells input).Nodup) {k : ℕ} (hk : k < input.len.val)
    (s : Side) :
    Navier.HangingFaceFlux.Quadtree.DualGap.residual input.depth.val (cells input)
      (candidateField input r S) (targetField input r S)
        (dualOf input r S) (cellOf (leafAt input k).cell) (toSide s) =
      side (cellOf (leafAt input k).cell) * residualOf input r k s /
        (24 * 2 ^ input.depth.val * S) := by
  have hp := pow_height (hc.range k hk).1
  unfold Navier.HangingFaceFlux.Quadtree.DualGap.residual dualSlot
  rw [traceFlux_eq hS hc hg hnd hk s, opposite_toSide, candidate_at hnd hk, candidate_at hnd hk,
    target_at hnd hk, target_at hnd hk, potential_at hnd hk, sgn_toSide]
  unfold residualOf errOf side
  rw [← hp]
  push_cast
  field_simp
  ring

theorem invForm_eq (f : QSide → ℚ) :
    invForm f = f (toSide .West) ^ 2 - f (toSide .West) * f (toSide .East) +
      f (toSide .East) ^ 2 + f (toSide .South) ^ 2 - f (toSide .South) * f (toSide .North) +
      f (toSide .North) ^ 2 := rfl

/-- The decoded leaf gap is the leaf gap word over the denominator. -/
theorem leafGap_eq {input : Input} {r : Request} {S : ℚ} (hS : S ≠ 0) (hc : Certified input)
    (hg : ClaimsGeometric input) (hnd : (cells input).Nodup) {k : ℕ} (hk : k < input.len.val) :
    leafGap input.depth.val (cells input) (candidateField input r S) (targetField input r S)
        (dualOf input r S) (cellOf (leafAt input k).cell) =
      (gapOf input r k : ℚ) / denominator input S := by
  unfold leafGap
  rw [invForm_eq]
  simp only [residual_eq hS hc hg hnd hk]
  unfold gapOf axisZ denominator side
  push_cast
  rw [four_pow]
  field_simp
  ring

/-- The decoded leaf energy is the leaf energy word over the denominator. -/
theorem leafEnergy_eq {input : Input} {r : Request} {S : ℚ} (hS : S ≠ 0) (hc : Certified input)
    (hnd : (cells input).Nodup) {k : ℕ} (hk : k < input.len.val) :
    side (cellOf (leafAt input k).cell) ^ 2 *
        meanSq (fun s => candidateField input r S (cellOf (leafAt input k).cell) s -
          targetField input r S (cellOf (leafAt input k).cell) s) =
      (energyOf input r k : ℚ) / denominator input S := by
  have hp := pow_height (hc.range k hk).1
  unfold meanSq
  rw [show (Navier.HangingFaceFlux.RepairContract.OldOptimum.Side.west : QSide) = toSide .West
    from rfl, show (Navier.HangingFaceFlux.RepairContract.OldOptimum.Side.east : QSide) =
    toSide .East from rfl, show (Navier.HangingFaceFlux.RepairContract.OldOptimum.Side.south :
    QSide) = toSide .South from rfl, show
    (Navier.HangingFaceFlux.RepairContract.OldOptimum.Side.north : QSide) = toSide .North from rfl]
  simp only [candidate_at hnd hk, target_at hnd hk]
  unfold energyOf segmentZ errOf denominator side
  push_cast
  rw [four_pow, four_pow, ← hp]
  field_simp
  ring

theorem sum_range_map (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sum_cells (input : Input) (f : QCell → ℚ) :
    ((cells input).map f).sum =
      ∑ k ∈ Finset.range input.len.val, f (cellOf (leafAt input k).cell) := by
  unfold cells
  rw [List.map_map, sum_range_map]
  rfl

/-! ## Accepted certificates -/

/-- An accepted certificate on a certified input with geometric claims and distinct cells
decodes to a strongly tied candidate and a strong dual, and its numerators over
`144 · 4^D · S²` are `energy` and `gap`. -/
theorem accepted_decode {input : Input} {r : Request} {cert : rt0_mesh.CertifiedRt0Gap}
    (hm : rt0_mesh.certify_rt0_quadtree input = ok (.Ok ⟨input⟩))
    (hv : rt0_mesh.verify_rt0_gap ⟨input⟩ r = ok (.Ok cert)) (hg : ClaimsGeometric input)
    (hnd : (cells input).Nodup) {S : ℚ} (hS : S ≠ 0) :
    Strong input.depth.val (cells input) (candidateField input r S) ∧
      StrongDual input.depth.val (cells input) (dualOf input r S) ∧
      energy (cells input) (candidateField input r S) (targetField input r S) =
        (cert.energy_numerator.val : ℚ) / denominator input S ∧
      gap input.depth.val (cells input) (candidateField input r S) (targetField input r S)
          (dualOf input r S) = (cert.gap_numerator.val : ℚ) / denominator input S := by
  have hc := (certified_of_certify hm).2
  obtain ⟨-, -, he, hgap⟩ := verify_numerators hm hv
  obtain ⟨-, hadm, hdual, -, -⟩ := (verify_accepts_iff hm r).1 ⟨cert, hv⟩
  refine ⟨strong_candidate S hc hg hnd hadm, strong_dual S hc hg hnd hdual, ?_, ?_⟩
  · have he' : (cert.energy_numerator.val : ℚ) = (energySum input r input.len.val : ℚ) := by
      exact_mod_cast he
    rw [he', energySum, Navier.HangingFaceFlux.Quadtree.energy, sum_cells]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk => leafEnergy_eq hS hc hnd (Finset.mem_range.mp hk)
  · have hg' : (cert.gap_numerator.val : ℚ) = (gapSum input r input.len.val : ℚ) := by
      exact_mod_cast hgap
    rw [hg', gapSum, gap, sum_cells]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk => leafGap_eq hS hc hg hnd (Finset.mem_range.mp hk)

/-- An accepted certificate on a certified input with geometric claims and distinct cells: its
energy minus gap numerator over `144 · 4^D · S²` is at most the squared L² mismatch to the
decoded target of every strongly tied field with the decoded candidate's data. -/
theorem accepted_gap_bound {input : Input} {r : Request} {cert : rt0_mesh.CertifiedRt0Gap}
    (hm : rt0_mesh.certify_rt0_quadtree input = ok (.Ok ⟨input⟩))
    (hv : rt0_mesh.verify_rt0_gap ⟨input⟩ r = ok (.Ok cert)) (hg : ClaimsGeometric input)
    (hnd : (cells input).Nodup) {S : ℚ} (hS : S ≠ 0) {v : Field}
    (hvs : Strong input.depth.val (cells input) v)
    (hdata : SameData input.depth.val (cells input) (candidateField input r S) v) :
    ((cert.energy_numerator.val : ℚ) - cert.gap_numerator.val) / denominator input S ≤
      energy (cells input) v (targetField input r S) := by
  obtain ⟨hu, hd, he, hgap⟩ := accepted_decode hm hv hg hnd hS
  have := Navier.HangingFaceFlux.Quadtree.DualGap.energy_sub_gap_le_of_strong hnd hd hu hvs hdata
    (q := targetField input r S)
  rw [he, hgap] at this
  rw [sub_div]
  exact this

end Navier.HangingFaceFluxSource.RT0Mesh
