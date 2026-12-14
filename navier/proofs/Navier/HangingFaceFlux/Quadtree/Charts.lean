import Navier.HangingFaceFlux.Quadtree.Flux

/-! Frozen repair on one five-cell chart of a mesh. With the exterior of the chart frozen and
the chart sources kept, the strong competitors differ by the circulation of the sibling
quadruple alone, and the weak competitors also by the split of the hanging face. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)
open Cell

/-! ## Five-cell charts and their multiplicity -/

/-- `K` and the four children of the equal square across side `s` are leaves. -/
def Chart (L : List Cell) (K : Cell) (s : Side) : Prop :=
  K ∈ L ∧ ∃ B, K.across s = some B ∧ ∀ c ∈ B.children, c ∈ L

/-- All four children of an optional square are leaves. -/
def KidsIn (L : List Cell) : Option Cell → Prop
  | some B => ∀ c ∈ B.children, c ∈ L
  | none => False

instance (L : List Cell) (o : Option Cell) : Decidable (KidsIn L o) := by
  cases o <;> unfold KidsIn <;> infer_instance

instance (L : List Cell) (K : Cell) (s : Side) : Decidable (Chart L K s) :=
  decidable_of_iff (K ∈ L ∧ KidsIn L (K.across s)) (by
    unfold Chart
    cases K.across s <;> simp [KidsIn])

/-- `K` followed by the four children of the square across its side `s`, when that square exists;
the five members of the chart when the chart exists. -/
def chartCells (K : Cell) (s : Side) : List Cell :=
  K :: ((K.across s).map Cell.children).getD []

theorem mem_chartCells {K A : Cell} {s : Side} :
    A ∈ chartCells K s ↔ A = K ∨ ∃ B, K.across s = some B ∧ A ∈ B.children := by
  unfold chartCells
  cases K.across s <;> simp

/-- A leaf whose side meets a strictly finer leaf. -/
def HangingFace (D : ℕ) (L : List Cell) (K : Cell) (s : Side) : Prop :=
  K ∈ L ∧ ∃ M ∈ L, K.l < M.l ∧ SideAdj D K s M

instance (D : ℕ) (L : List Cell) (K : Cell) (s : Side) : Decidable (HangingFace D L K s) := by
  unfold HangingFace; infer_instance

/-! ## Tiling arithmetic -/

theorem contains_div {D : ℕ} {Q : Cell} {x y : ℕ} (h : Contains D Q x y) :
    x / Q.w D = Q.i ∧ y / Q.w D = Q.j := by
  unfold Contains x0 y0 at h
  exact ⟨Nat.div_eq_of_lt_le h.1 (by rw [add_mul, one_mul]; exact h.2.1),
    Nat.div_eq_of_lt_le h.2.2.1 (by rw [add_mul, one_mul]; exact h.2.2.2)⟩

theorem contains_of_div {D : ℕ} {Q : Cell} {x y : ℕ} (hx : x / Q.w D = Q.i) (hy : y / Q.w D = Q.j) :
    Contains D Q x y := by
  have hw := Q.w_pos D
  have ex := Nat.div_add_mod' x (Q.w D)
  have ey := Nat.div_add_mod' y (Q.w D)
  have mx := Nat.mod_lt x hw
  have my := Nat.mod_lt y hw
  rw [hx] at ex
  rw [hy] at ey
  unfold Contains x0 y0
  have := Nat.zero_le (x % w D Q)
  have := Nat.zero_le (y % w D Q)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A coarser square sees every point of a finer square at the same coordinates. -/
theorem div_coarser {D m : ℕ} {B : Cell} (hm : m ≤ B.l) (hB : B.l ≤ D) {x c : ℕ}
    (hx : x / B.w D = c) : x / 2 ^ (D - m) = c / 2 ^ (B.l - m) := by
  have : 2 ^ (D - m) = B.w D * 2 ^ (B.l - m) := by
    unfold w; rw [← pow_add]; congr 1; omega
  rw [this, ← Nat.div_div_eq_div_mul, hx]

theorem div_child {D : ℕ} {B : Cell} (hB : B.l < D) {a b : Fin 2} {x : ℕ}
    (hx : x / (B.child a b).w D = (B.child a b).i) : x / B.w D = B.i := by
  rw [w_split hB, ← child_w D B a b, mul_comm, ← Nat.div_div_eq_div_mul, hx]
  simp only [child]
  omega

theorem div_child_j {D : ℕ} {B : Cell} (hB : B.l < D) {a b : Fin 2} {y : ℕ}
    (hy : y / (B.child a b).w D = (B.child a b).j) : y / B.w D = B.j := by
  rw [w_split hB, ← child_w D B a b, mul_comm, ← Nat.div_div_eq_div_mul, hy]
  simp only [child]
  omega

theorem aligned_eq {w a b : ℕ} (ha : w ∣ a) (hb : w ∣ b) (h1 : a ≤ b) (h2 : b < a + w) :
    a = b := by
  obtain ⟨α, rfl⟩ := ha
  obtain ⟨β, rfl⟩ := hb
  have hw : 0 < w := by omega
  have : α ≤ β := Nat.le_of_mul_le_mul_left h1 hw
  have : β < α + 1 := Nat.lt_of_mul_lt_mul_left (a := w) (by rw [mul_add, mul_one]; exact h2)
  have : α = β := by omega
  rw [this]

theorem aligned_le {w a b : ℕ} (ha : w ∣ a) (hb : w ∣ b) (h : a < b) : a + w ≤ b := by
  obtain ⟨α, rfl⟩ := ha
  obtain ⟨β, rfl⟩ := hb
  have : α < β := Nat.lt_of_mul_lt_mul_left h
  calc w * α + w = w * (α + 1) := by ring
    _ ≤ w * β := Nat.mul_le_mul_left _ this

theorem w_dvd {D : ℕ} {Q c : Cell} (h : c.l ≤ Q.l) : Q.w D ∣ c.w D :=
  pow_dvd_pow 2 (by omega)

theorem w_dvd_x0 {D : ℕ} {Q c : Cell} (h : c.l ≤ Q.l) : Q.w D ∣ c.x0 D :=
  Dvd.dvd.mul_left (w_dvd h) _

theorem w_dvd_y0 {D : ℕ} {Q c : Cell} (h : c.l ≤ Q.l) : Q.w D ∣ c.y0 D :=
  Dvd.dvd.mul_left (w_dvd h) _

theorem x0_add_w_le {D : ℕ} {c : Cell} (hl : c.l ≤ D) (hi : c.i < 2 ^ c.l) :
    c.x0 D + c.w D ≤ 2 ^ D := by
  unfold x0 w
  calc c.i * 2 ^ (D - c.l) + 2 ^ (D - c.l) = (c.i + 1) * 2 ^ (D - c.l) := by ring
    _ ≤ 2 ^ c.l * 2 ^ (D - c.l) := Nat.mul_le_mul_right _ hi
    _ = 2 ^ D := by rw [← pow_add]; congr 1; omega

theorem y0_add_w_le {D : ℕ} {c : Cell} (hl : c.l ≤ D) (hj : c.j < 2 ^ c.l) :
    c.y0 D + c.w D ≤ 2 ^ D := by
  unfold y0 w
  calc c.j * 2 ^ (D - c.l) + 2 ^ (D - c.l) = (c.j + 1) * 2 ^ (D - c.l) := by ring
    _ ≤ 2 ^ c.l * 2 ^ (D - c.l) := Nat.mul_le_mul_right _ hj
    _ = 2 ^ D := by rw [← pow_add]; congr 1; omega

theorem tiles_unique {D : ℕ} {L : List Cell} (ht : Tiles D L) {Q Q' : Cell} (hQ : Q ∈ L)
    (hQ' : Q' ∈ L) {x y : ℕ} (hx : x < 2 ^ D) (hy : y < 2 ^ D) (h : Contains D Q x y)
    (h' : Contains D Q' x y) : Q = Q' := by
  obtain ⟨X, hX⟩ := List.length_eq_one_iff.1 (ht.2 x hx y hy)
  have m1 : Q ∈ L.filter fun c => decide (Contains D c x y) := List.mem_filter.2 ⟨hQ, by simpa⟩
  have m2 : Q' ∈ L.filter fun c => decide (Contains D c x y) := List.mem_filter.2 ⟨hQ', by simpa⟩
  rw [hX] at m1 m2
  simp only [List.mem_singleton] at m1 m2
  rw [m1, m2]

theorem tiles_cover {D : ℕ} {L : List Cell} (ht : Tiles D L) {x y : ℕ} (hx : x < 2 ^ D)
    (hy : y < 2 ^ D) : ∃ Q ∈ L, Contains D Q x y := by
  obtain ⟨X, hX⟩ := List.length_eq_one_iff.1 (ht.2 x hx y hy)
  have : X ∈ L.filter fun c => decide (Contains D c x y) := by rw [hX]; simp
  obtain ⟨h1, h2⟩ := List.mem_filter.1 this
  exact ⟨X, h1, by simpa using h2⟩

/-- The leaf covering a point of a refined square `B` with a leaf child is neither `B` nor
coarser. -/
theorem cover_level {D : ℕ} {L : List Cell} (ht : Tiles D L) {B M Q : Cell} (hBD : B.l < D)
    (hM : M ∈ L) (hMB : M ∈ B.children) (hQ : Q ∈ L) {x y : ℕ} (hx : x / B.w D = B.i)
    (hy : y / B.w D = B.j) (hQc : Contains D Q x y) : B.l + 1 ≤ Q.l := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hQD : Q.l ≤ D := (ht.1 Q hQ).1
  obtain ⟨a, b, rfl⟩ := mem_children.1 hMB
  have hMD : (B.child a b).l ≤ D := (ht.1 _ hM).1
  have hMi := (ht.1 _ hM).2.1
  have hMj := (ht.1 _ hM).2.2
  -- the corner of M has the same coarse coordinates
  have cM : Contains D (B.child a b) ((B.child a b).x0 D) ((B.child a b).y0 D) := by
    have := (B.child a b).w_pos D
    unfold Contains; omega
  obtain ⟨cx, cy⟩ := contains_div cM
  have mx := div_child hBD cx
  have my := div_child_j hBD cy
  obtain ⟨qx, qy⟩ := contains_div hQc
  have hle : Q.l ≤ B.l := by omega
  have e1 := div_coarser hle hBD.le hx
  have e2 := div_coarser hle hBD.le hy
  have e3 := div_coarser hle hBD.le mx
  have e4 := div_coarser hle hBD.le my
  have hQw : Q.w D = 2 ^ (D - Q.l) := rfl
  have cQ : Contains D Q ((B.child a b).x0 D) ((B.child a b).y0 D) :=
    contains_of_div (by rw [hQw, e3, ← e1, ← hQw, qx]) (by rw [hQw, e4, ← e2, ← hQw, qy])
  have := tiles_unique ht hQ hM (by have := x0_add_w_le hMD hMi; have := (B.child a b).w_pos D; omega)
    (by have := y0_add_w_le hMD hMj; have := (B.child a b).w_pos D; omega) cQ cM
  subst this
  simp only [child] at hlt
  omega

/-- The number of charts with the given leaf among their five members. -/
def multiplicity (L : List Cell) (A : Cell) : ℕ :=
  ((L.toFinset ×ˢ (Finset.univ : Finset Side)).filter
    fun p => Chart L p.1 p.2 ∧ A ∈ chartCells p.1 p.2).card

theorem child_not_mem {D : ℕ} {L : List Cell} (hlev : ∀ c ∈ L, c.l ≤ D) (hsep : Separated D L)
    {c : Cell} (hc : c ∈ L) (a b : Fin 2) : c.child a b ∉ L := by
  intro h
  have hl := hlev _ h
  simp only [child] at hl
  refine hsep c hc _ h ?_ (overlap_child (by omega) a b)
  intro e
  have := congrArg Cell.l e
  simp only [child] at this
  omega

theorem grandchild_not_mem {D : ℕ} {L : List Cell} (hlev : ∀ c ∈ L, c.l ≤ D)
    (hsep : Separated D L) {c : Cell} (hc : c ∈ L) (a b a' b' : Fin 2) :
    (c.child a b).child a' b' ∉ L := by
  intro h
  have hl := hlev _ h
  simp only [child] at hl
  refine hsep c hc _ h ?_ (overlap_grandchild (by omega) a b a' b')
  intro e
  have := congrArg Cell.l e
  simp only [child] at this
  omega

/-- H4. In a leaf list with levels at most `D` and pairwise disjoint interiors (`Separated`;
neither balance nor tiling is assumed) every cell lies in at most four five-cell charts. A coarse
role on a side excludes the fine role of the parent on the same side. -/
theorem chart_multiplicity_le_four {D : ℕ} {L : List Cell} (hlev : ∀ c ∈ L, c.l ≤ D)
    (hsep : Separated D L) (A : Cell) : multiplicity L A ≤ 4 := by
  classical
  let f : Cell × Side → Side := fun p => if p.1 = A then p.2 else opposite p.2
  have inj : Set.InjOn f ((L.toFinset ×ˢ (Finset.univ : Finset Side)).filter
      fun p => Chart L p.1 p.2 ∧ A ∈ chartCells p.1 p.2) := by
    rintro ⟨K, s⟩ hp ⟨K', s'⟩ hq hf
    simp only [Finset.coe_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_univ,
      and_true, Set.mem_setOf_eq] at hp hq
    obtain ⟨hK, ⟨-, B, hB, hBk⟩, hA⟩ := hp
    obtain ⟨hK', ⟨-, B', hB', hBk'⟩, hA'⟩ := hq
    -- a fine member determines the parent and the side
    have fine_role : ∀ {K₀ : Cell} {s₀ : Side} {B₀ : Cell}, K₀.across s₀ = some B₀ →
        A ∈ chartCells K₀ s₀ → K₀ ≠ A → ∃ a b, A = B₀.child a b := by
      intro K₀ s₀ B₀ h₀ hA₀ hne
      rcases mem_chartCells.1 hA₀ with e | ⟨B₁, h₁, hm⟩
      · exact absurd e.symm hne
      · rw [h₀] at h₁; cases h₁; exact mem_children.1 hm
    -- a leaf cannot be both a coarse member on side `s` and a fine member from side `s`
    have cross : ∀ {s₀ : Side} {B₀ K₁ B₁ : Cell}, A.across s₀ = some B₀ →
        (∀ c ∈ B₀.children, c ∈ L) → K₁ ∈ L → K₁.across (opposite s₀) = some B₁ →
        (∀ c ∈ B₁.children, c ∈ L) → (∃ a b, A = B₁.child a b) → False := by
      intro s₀ B₀ K₁ B₁ h₀ k₀ hK₁ h₁ k₁ ⟨a, b, hAB⟩
      subst hAB
      have hBK : B₁.across s₀ = some K₁ := by simpa using across_opposite h₁
      rcases across_child h₀ with ⟨a', b', e⟩ | ⟨K₂, hK₂, a', b', e⟩
      · subst e
        have hsib : B₁.child a' b' ∈ L := k₁ _ (mem_children.2 ⟨a', b', rfl⟩)
        exact child_not_mem hlev hsep hsib 0 0 (k₀ _ (mem_children.2 ⟨0, 0, rfl⟩))
      · rw [hBK] at hK₂; cases hK₂; subst e
        exact grandchild_not_mem hlev hsep hK₁ a' b' 0 0 (k₀ _ (mem_children.2 ⟨0, 0, rfl⟩))
    simp only [f] at hf
    by_cases e : K = A <;> by_cases e' : K' = A <;> simp only [e, e', if_true, if_false] at hf
    · subst e; subst e'; subst hf; rfl
    · subst e; subst hf
      exact (cross hB hBk hK' (by simpa using hB') hBk' (fine_role hB' hA' e')).elim
    · subst e'
      exact (cross hB' hBk' hK (by rw [← hf]; simpa using hB) hBk (fine_role hB hA e)).elim
    · have hs : s = s' := by
        have := congrArg opposite hf; simpa using this
      subst hs
      obtain ⟨a, b, hA1⟩ := fine_role hB hA e
      obtain ⟨a', b', hA2⟩ := fine_role hB' hA' e'
      have := (child_injective (hA1.symm.trans hA2)).1
      subst this
      rw [across_injective hB hB']
  calc multiplicity L A ≤ (Finset.univ : Finset Side).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) inj
    _ = 4 := rfl

/-- Every five-cell chart of a leaf list, once each. `List.dedup` keeps the last occurrence of a
repeated key, so the order is not leaf order when leaves repeat. The multiplicity and mismatch
bounds do not depend on the order. The witnesses assert the current enumeration order. -/
def charts (L : List Cell) : List (Cell × Side) :=
  (L.flatMap fun K => (allSides.filter fun s => decide (Chart L K s)).map (K, ·)).dedup

theorem mem_charts {L : List Cell} {p : Cell × Side} : p ∈ charts L ↔ Chart L p.1 p.2 := by
  unfold charts
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨K, -, hp⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    simpa using (List.mem_filter.1 hs).2
  · intro h
    exact ⟨p.1, h.1, List.mem_map.2 ⟨p.2, List.mem_filter.2 ⟨mem_allSides _, by simpa using h⟩, rfl⟩⟩

/-- Sum of the chart mismatches, each over its own five cells. -/
def chartEnergySum (L : List Cell) (u q : Field) : ℚ :=
  ((charts L).map fun p => energy (chartCells p.1 p.2) u q).sum

/-! ## Frozen repair on one chart -/

@[simp] theorem child_eq_child {B : Cell} {a b a' b' : Fin 2} :
    B.child a b = B.child a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h; exact ⟨(child_injective h).2.1, (child_injective h).2.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The two children of `B` facing the coarse cell, in tangential order. -/
def near (s : Side) (B : Cell) : Cell × Cell :=
  match s with
  | .east => (B.child 0 0, B.child 0 1)
  | .west => (B.child 1 0, B.child 1 1)
  | .north => (B.child 0 0, B.child 1 0)
  | .south => (B.child 0 1, B.child 1 1)

/-- The two children of `B` away from the coarse cell. -/
def far (s : Side) (B : Cell) : Cell × Cell :=
  match s with
  | .east => (B.child 1 0, B.child 1 1)
  | .west => (B.child 0 0, B.child 0 1)
  | .north => (B.child 0 1, B.child 1 1)
  | .south => (B.child 0 0, B.child 1 0)

/-- Four face values in the order west, east, south, north. -/
def sideVal (w e so n : ℚ) : Side → ℚ
  | .west => w | .east => e | .south => so | .north => n

@[simp] theorem sideVal_west (w e so n : ℚ) : sideVal w e so n .west = w := rfl
@[simp] theorem sideVal_east (w e so n : ℚ) : sideVal w e so n .east = e := rfl
@[simp] theorem sideVal_south (w e so n : ℚ) : sideVal w e so n .south = so := rfl
@[simp] theorem sideVal_north (w e so n : ℚ) : sideVal w e so n .north = n := rfl

/-- Circulation of the sibling quadruple in global normals. -/
def circ (B c : Cell) (σ : Side) : ℚ :=
  if c = B.child 0 0 then sideVal 0 1 0 (-1) σ
  else if c = B.child 1 0 then sideVal 1 0 0 1 σ
  else if c = B.child 0 1 then sideVal 0 (-1) (-1) 0 σ
  else if c = B.child 1 1 then sideVal (-1) 0 1 0 σ
  else 0

/-- Split of the hanging face on side `s`: the near halves move by `±1` and their shared
face carries the difference, as in `NeighborPair.project`. -/
def split (s : Side) (B c : Cell) (σ : Side) : ℚ :=
  match s with
  | .east => if c = B.child 0 0 then sideVal 1 0 0 1 σ
      else if c = B.child 0 1 then sideVal (-1) 0 1 0 σ else 0
  | .west => if c = B.child 1 0 then sideVal 0 1 0 (-1) σ
      else if c = B.child 1 1 then sideVal 0 (-1) (-1) 0 σ else 0
  | .north => if c = B.child 0 0 then sideVal 0 1 1 0 σ
      else if c = B.child 1 0 then sideVal 1 0 (-1) 0 σ else 0
  | .south => if c = B.child 0 1 then sideVal 0 (-1) 0 1 σ
      else if c = B.child 1 1 then sideVal (-1) 0 0 (-1) σ else 0

/-- The eight faces shared inside the quadruple. -/
def Internal (B c : Cell) (σ : Side) : Prop :=
  (c = B.child 0 0 ∧ (σ = .east ∨ σ = .north)) ∨ (c = B.child 1 0 ∧ (σ = .west ∨ σ = .north)) ∨
    (c = B.child 0 1 ∧ (σ = .east ∨ σ = .south)) ∨ (c = B.child 1 1 ∧ (σ = .west ∨ σ = .south))

/-- Faces released by the frozen repair: the hanging face, its two halves and the internal faces. -/
def Free (K : Cell) (s : Side) (B c : Cell) (σ : Side) : Prop :=
  (c = K ∧ σ = s) ∨ ((c = (near s B).1 ∨ c = (near s B).2) ∧ σ = opposite s) ∨ Internal B c σ

/-- The weak hanging tie and the four internal continuities. -/
structure WeakTied (K : Cell) (s : Side) (B : Cell) (u : Field) : Prop where
  hang : 2 * u K s = u (near s B).1 (opposite s) + u (near s B).2 (opposite s)
  x0 : u (B.child 0 0) .east = u (B.child 1 0) .west
  x1 : u (B.child 0 1) .east = u (B.child 1 1) .west
  y0 : u (B.child 0 0) .north = u (B.child 0 1) .south
  y1 : u (B.child 1 0) .north = u (B.child 1 1) .south

/-- The hanging face equals both halves. -/
structure StrongTied (K : Cell) (s : Side) (B : Cell) (u : Field) : Prop extends WeakTied K s B u where
  half0 : u K s = u (near s B).1 (opposite s)
  half1 : u K s = u (near s B).2 (opposite s)

/-- Only released faces change and every chart source is kept. -/
structure Competitor (K : Cell) (s : Side) (B : Cell) (u v : Field) : Prop where
  frozen : ∀ c σ, ¬ Free K s B c σ → v c σ = u c σ
  net_eq : ∀ c ∈ K :: B.children, net v c = net u c

theorem circ_eq_zero {B c : Cell} {σ : Side} (h : ¬ Internal B c σ) : circ B c σ = 0 := by
  unfold circ
  unfold Internal at h
  split_ifs with h1 h2 h3 h4 <;> cases σ <;> simp_all

theorem split_eq_zero {K B c : Cell} {s : Side} {σ : Side} (h : ¬ Free K s B c σ) :
    split s B c σ = 0 := by
  unfold split
  unfold Free Internal near at h
  cases s <;> dsimp only at h ⊢ <;> split_ifs with h1 h2 <;> cases σ <;> simp_all [opposite]

theorem ne_child_of_across {K B : Cell} {s : Side} (h : K.across s = some B) (a b : Fin 2) :
    K ≠ B.child a b := by
  intro e
  have := congrArg Cell.l e
  simp only [child, (across_spec h).1] at this
  omega

set_option linter.unusedSimpArgs false in
/-- Every weak competitor differs from the field by the circulation and the split. -/
theorem weak_competitor_eq {K B : Cell} {s : Side} (hB : K.across s = some B) {u v : Field}
    (hu : WeakTied K s B u) (hc : Competitor K s B u v) (hv : WeakTied K s B v) :
    ∃ t r : ℚ, v = u + t • circ B + r • split s B := by
  have hK := ne_child_of_across hB
  have hK' : ∀ a b, B.child a b ≠ K := fun a b e => hK a b e.symm
  have n0 := hc.net_eq (B.child 0 0) (by simp [children])
  have n1 := hc.net_eq (B.child 1 0) (by simp [children])
  have n2 := hc.net_eq (B.child 1 1) (by simp [children])
  have n3 := hc.net_eq (B.child 0 1) (by simp [children])
  have nK := hc.net_eq K (by simp)
  have fz : ∀ c σ, ¬ Free K s B c σ → v c σ = u c σ := hc.frozen
  have hu' := hu; have hv' := hv
  obtain ⟨uh, ux0, ux1, uy0, uy1⟩ := hu'
  obtain ⟨vh, vx0, vx1, vy0, vy1⟩ := hv'
  unfold net at n0 n1 n2 n3 nK
  cases s
  · -- west
    have a1 := fz K .east (by simp [Free, Internal, near, opposite, hK, hK'])
    have a2 := fz K .south (by simp [Free, Internal, near, opposite, hK, hK'])
    have a3 := fz K .north (by simp [Free, Internal, near, opposite, hK, hK'])
    have b1 := fz (B.child 0 0) .west (by simp [Free, Internal, near, opposite, hK, hK'])
    have b2 := fz (B.child 0 0) .south (by simp [Free, Internal, near, opposite, hK, hK'])
    have b3 := fz (B.child 1 0) .south (by simp [Free, Internal, near, opposite, hK, hK'])
    have b4 := fz (B.child 0 1) .west (by simp [Free, Internal, near, opposite, hK, hK'])
    have b5 := fz (B.child 0 1) .north (by simp [Free, Internal, near, opposite, hK, hK'])
    have b6 := fz (B.child 1 1) .north (by simp [Free, Internal, near, opposite, hK, hK'])
    simp only [near, opposite] at uh vh
    refine ⟨v (B.child 0 0) .east - u (B.child 0 0) .east,
      v (B.child 1 0) .east - u (B.child 1 0) .east, ?_⟩
    funext c σ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hf : Free K .west B c σ
    · rcases hf with ⟨rfl, rfl⟩ | ⟨h | h, rfl⟩ | h
      · simp [circ, split, hK, hK']; linarith
      · subst h; simp [circ, split, opposite, near]
      · subst h; simp [circ, split, opposite, near]; linarith
      · unfold Internal at h
        rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
          simp [circ, split] <;> linarith
    · rw [fz c σ hf, split_eq_zero hf, circ_eq_zero (fun h => hf (Or.inr (Or.inr h)))]
      ring
  · -- east
    have a1 := fz K .west (by simp [Free, Internal, near, opposite, hK, hK'])
    have a2 := fz K .south (by simp [Free, Internal, near, opposite, hK, hK'])
    have a3 := fz K .north (by simp [Free, Internal, near, opposite, hK, hK'])
    have b1 := fz (B.child 1 0) .east (by simp [Free, Internal, near, opposite, hK, hK'])
    have b2 := fz (B.child 0 0) .south (by simp [Free, Internal, near, opposite, hK, hK'])
    have b3 := fz (B.child 1 0) .south (by simp [Free, Internal, near, opposite, hK, hK'])
    have b4 := fz (B.child 1 1) .east (by simp [Free, Internal, near, opposite, hK, hK'])
    have b5 := fz (B.child 0 1) .north (by simp [Free, Internal, near, opposite, hK, hK'])
    have b6 := fz (B.child 1 1) .north (by simp [Free, Internal, near, opposite, hK, hK'])
    simp only [near, opposite] at uh vh
    refine ⟨v (B.child 1 0) .west - u (B.child 1 0) .west,
      v (B.child 0 0) .west - u (B.child 0 0) .west, ?_⟩
    funext c σ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hf : Free K .east B c σ
    · rcases hf with ⟨rfl, rfl⟩ | ⟨h | h, rfl⟩ | h
      · simp [circ, split, hK, hK']; linarith
      · subst h; simp [circ, split, opposite, near]
      · subst h; simp [circ, split, opposite, near]; linarith
      · unfold Internal at h
        rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
          simp [circ, split] <;> linarith
    · rw [fz c σ hf, split_eq_zero hf, circ_eq_zero (fun h => hf (Or.inr (Or.inr h)))]
      ring
  · -- south
    have a1 := fz K .west (by simp [Free, Internal, near, opposite, hK, hK'])
    have a2 := fz K .east (by simp [Free, Internal, near, opposite, hK, hK'])
    have a3 := fz K .north (by simp [Free, Internal, near, opposite, hK, hK'])
    have b1 := fz (B.child 0 0) .west (by simp [Free, Internal, near, opposite, hK, hK'])
    have b2 := fz (B.child 0 0) .south (by simp [Free, Internal, near, opposite, hK, hK'])
    have b3 := fz (B.child 1 0) .south (by simp [Free, Internal, near, opposite, hK, hK'])
    have b4 := fz (B.child 1 0) .east (by simp [Free, Internal, near, opposite, hK, hK'])
    have b5 := fz (B.child 0 1) .west (by simp [Free, Internal, near, opposite, hK, hK'])
    have b6 := fz (B.child 1 1) .east (by simp [Free, Internal, near, opposite, hK, hK'])
    simp only [near, opposite] at uh vh
    refine ⟨v (B.child 0 0) .east - u (B.child 0 0) .east,
      v (B.child 0 1) .north - u (B.child 0 1) .north, ?_⟩
    funext c σ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hf : Free K .south B c σ
    · rcases hf with ⟨rfl, rfl⟩ | ⟨h | h, rfl⟩ | h
      · simp [circ, split, hK, hK']; linarith
      · subst h; simp [circ, split, opposite, near]
      · subst h; simp [circ, split, opposite, near]; linarith
      · unfold Internal at h
        rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
          simp [circ, split] <;> linarith
    · rw [fz c σ hf, split_eq_zero hf, circ_eq_zero (fun h => hf (Or.inr (Or.inr h)))]
      ring
  · -- north
    have a1 := fz K .west (by simp [Free, Internal, near, opposite, hK, hK'])
    have a2 := fz K .east (by simp [Free, Internal, near, opposite, hK, hK'])
    have a3 := fz K .south (by simp [Free, Internal, near, opposite, hK, hK'])
    have b1 := fz (B.child 0 0) .west (by simp [Free, Internal, near, opposite, hK, hK'])
    have b2 := fz (B.child 0 1) .north (by simp [Free, Internal, near, opposite, hK, hK'])
    have b3 := fz (B.child 1 1) .north (by simp [Free, Internal, near, opposite, hK, hK'])
    have b4 := fz (B.child 1 0) .east (by simp [Free, Internal, near, opposite, hK, hK'])
    have b5 := fz (B.child 0 1) .west (by simp [Free, Internal, near, opposite, hK, hK'])
    have b6 := fz (B.child 1 1) .east (by simp [Free, Internal, near, opposite, hK, hK'])
    simp only [near, opposite] at uh vh
    refine ⟨u (B.child 0 1) .east - v (B.child 0 1) .east,
      v (B.child 0 0) .south - u (B.child 0 0) .south, ?_⟩
    funext c σ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hf : Free K .north B c σ
    · rcases hf with ⟨rfl, rfl⟩ | ⟨h | h, rfl⟩ | h
      · simp [circ, split, hK, hK']; linarith
      · subst h; simp [circ, split, opposite, near]
      · subst h; simp [circ, split, opposite, near]; linarith
      · unfold Internal at h
        rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
          simp [circ, split] <;> linarith
    · rw [fz c σ hf, split_eq_zero hf, circ_eq_zero (fun h => hf (Or.inr (Or.inr h)))]
      ring


theorem circ_near {B : Cell} (s : Side) :
    circ B (near s B).1 (opposite s) = 0 ∧ circ B (near s B).2 (opposite s) = 0 := by
  cases s <;> simp [circ, near, opposite]

theorem split_near (s : Side) (B : Cell) :
    split s B (near s B).1 (opposite s) = 1 ∧ split s B (near s B).2 (opposite s) = -1 := by
  cases s <;> simp [split, near, opposite]

theorem circ_coarse {K B : Cell} {s : Side} (hB : K.across s = some B) (σ : Side) :
    circ B K σ = 0 := by
  have hK := ne_child_of_across hB
  simp [circ, hK]

theorem split_coarse {K B : Cell} {s : Side} (hB : K.across s = some B) (σ : Side) :
    split s B K σ = 0 := by
  have hK := ne_child_of_across hB
  cases s <;> simp [split, hK]

/-- H6, the coarse cell is a spectator. Every strong competitor differs from the field by the
circulation of the quadruple alone, whichever coarse neighbour carries the chart. -/
theorem strong_competitor_eq {K B : Cell} {s : Side} (hB : K.across s = some B) {u v : Field}
    (hu : StrongTied K s B u) (hc : Competitor K s B u v) (hv : StrongTied K s B v) :
    ∃ t : ℚ, v = u + t • circ B := by
  obtain ⟨t, r, h⟩ := weak_competitor_eq hB hu.toWeakTied hc hv.toWeakTied
  have hK : v K s = u K s := by
    rw [h]; simp [circ_coarse hB, split_coarse hB]
  have h0 : v (near s B).1 (opposite s) = u (near s B).1 (opposite s) + r := by
    rw [h]; simp [(circ_near s).1, (split_near s B).1]
  have hr : r = 0 := by
    have := hv.half0; have := hu.half0
    linarith
  refine ⟨t, ?_⟩
  rw [h, hr, zero_smul, add_zero]

theorem net_circ (B c : Cell) : net (circ B) c = 0 := by
  unfold net circ
  split_ifs <;> simp

theorem net_split (s : Side) (B c : Cell) : net (split s B) c = 0 := by
  unfold net split
  cases s <;> dsimp only <;> split_ifs <;> simp

theorem circ_tied {K B : Cell} {s : Side} (hB : K.across s = some B) {u : Field}
    (hu : StrongTied K s B u) (t : ℚ) : StrongTied K s B (u + t • circ B) := by
  have hc := circ_coarse hB s
  have ⟨h0, h1⟩ := circ_near (B := B) s
  obtain ⟨⟨hh, x0, x1, y0, y1⟩, a0, a1⟩ := hu
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, h0, h1, mul_zero, add_zero] <;>
    first | linarith | simp [circ]; linarith

theorem circ_competitor {K B : Cell} {s : Side} (u : Field) (t : ℚ) :
    Competitor K s B u (u + t • circ B) where
  frozen c σ hf := by
    simp [circ_eq_zero (fun h => hf (Or.inr (Or.inr h)))]
  net_eq c _ := by
    unfold net
    have := net_circ B c
    unfold net at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination t * this

/-- The frozen strong repair of every chart on `B`: the mismatch minimizer along the
circulation. It depends on `B` only. -/
def chartRepair (L : List Cell) (q : Field) (B : Cell) (u : Field) : Field :=
  u + (-inner L (u - q) (circ B) / inner L (circ B) (circ B)) • circ B

theorem inner_circ_pos {L : List Cell} {B : Cell} (h : B.child 0 0 ∈ L) :
    0 < inner L (circ B) (circ B) := by
  unfold inner
  have hmem : side (B.child 0 0) ^ 2 * bil (circ B (B.child 0 0)) (circ B (B.child 0 0)) ∈
      L.map fun K => side K ^ 2 * bil (circ B K) (circ B K) := List.mem_map.2 ⟨_, h, rfl⟩
  have hle := List.single_le_sum (fun x hx => by
    obtain ⟨K, _, rfl⟩ := List.mem_map.1 hx
    have := inner_self_nonneg [K] (circ B)
    simpa [inner] using this) _ hmem
  have hpos : 0 < side (B.child 0 0) ^ 2 * bil (circ B (B.child 0 0)) (circ B (B.child 0 0)) := by
    have := side_pos (B.child 0 0)
    have hb : bil (circ B (B.child 0 0)) (circ B (B.child 0 0)) = 2 / 3 := by
      simp [bil, circ]; norm_num
    rw [hb]; positivity
  linarith

/-- The repair beats every strong competitor of its chart. -/
theorem chartRepair_le {L : List Cell} {q : Field} {K B : Cell} {s : Side}
    (hB : K.across s = some B) (hkid : B.child 0 0 ∈ L) {u v : Field}
    (hu : StrongTied K s B u) (hc : Competitor K s B u v) (hv : StrongTied K s B v) :
    energy L (chartRepair L q B u) q ≤ energy L v q := by
  obtain ⟨t, rfl⟩ := strong_competitor_eq hB hu hc hv
  have hN := inner_circ_pos hkid
  set N := inner L (circ B) (circ B)
  set I := inner L (u - q) (circ B)
  have e1 := energy_add_two L u q (circ B) 0 t 0
  have e2 := energy_add_two L u q (circ B) 0 (-I / N) 0
  simp only [zero_smul, add_zero, mul_zero, zero_mul, zero_pow two_ne_zero] at e1 e2
  unfold chartRepair
  rw [e1, e2]
  have key : (-I / N) * N = -I := by field_simp
  nlinarith [sq_nonneg (t * N + I), key]

/-- H6. For two charts across the same square `B`, with `B.child 0 0` a leaf and the field
strongly tied in both charts, the single field `chartRepair L q B u` is a frozen strong
competitor of each chart and beats every such competitor (by `strong_competitor_eq`), and it is
a fixed point of the repair. So the two frozen repair maps coincide on such fields and are
idempotent: they commute and one sweep reaches the joint frozen optimum. -/
theorem strong_chart_repairs_commute {L : List Cell} {q : Field} {K₁ K₂ B : Cell} {s₁ s₂ : Side}
    (h₁ : K₁.across s₁ = some B) (h₂ : K₂.across s₂ = some B) (hkid : B.child 0 0 ∈ L)
    {u : Field} (hu₁ : StrongTied K₁ s₁ B u) (hu₂ : StrongTied K₂ s₂ B u) :
    (Competitor K₁ s₁ B u (chartRepair L q B u) ∧ StrongTied K₁ s₁ B (chartRepair L q B u) ∧
      ∀ v, Competitor K₁ s₁ B u v → StrongTied K₁ s₁ B v →
        energy L (chartRepair L q B u) q ≤ energy L v q) ∧
    (Competitor K₂ s₂ B u (chartRepair L q B u) ∧ StrongTied K₂ s₂ B (chartRepair L q B u) ∧
      ∀ v, Competitor K₂ s₂ B u v → StrongTied K₂ s₂ B v →
        energy L (chartRepair L q B u) q ≤ energy L v q) ∧
    chartRepair L q B (chartRepair L q B u) = chartRepair L q B u := by
  refine ⟨⟨circ_competitor u _, circ_tied h₁ hu₁ _, fun v hc hv => chartRepair_le h₁ hkid hu₁ hc hv⟩,
    ⟨circ_competitor u _, circ_tied h₂ hu₂ _, fun v hc hv => chartRepair_le h₂ hkid hu₂ hc hv⟩, ?_⟩
  have hN := inner_circ_pos hkid
  set N := inner L (circ B) (circ B)
  set c := -inner L (u - q) (circ B) / N
  have hzero : inner L (u + c • circ B - q) (circ B) = 0 := by
    have : u + c • circ B - q = (u - q) + c • circ B := by abel
    rw [this, inner_add_left, inner_smul_left]
    simp only [c]
    field_simp
    ring
  show u + c • circ B + (-inner L (u + c • circ B - q) (circ B) / N) • circ B = u + c • circ B
  rw [hzero, neg_zero, zero_div, zero_smul, add_zero]

/-- The frozen weak update of the chart on side `s`: Cramer's rule along the circulation and the
split, with the mismatch summed over the cells of `L`. For a weakly tied input a
positive definite Gram matrix suffices for it to be the mismatch minimizer
(`weakRepair_isMinimizer`); that condition is not necessary. When the determinant
`a * d - b * b` is zero both quotients are zero and the input is returned. -/
def weakRepair (L : List Cell) (q : Field) (s : Side) (B : Cell) (u : Field) : Field :=
  let a := inner L (circ B) (circ B)
  let b := inner L (circ B) (split s B)
  let d := inner L (split s B) (split s B)
  let i := inner L (u - q) (circ B)
  let j := inner L (u - q) (split s B)
  u + ((b * j - d * i) / (a * d - b * b)) • circ B + ((b * i - a * j) / (a * d - b * b)) • split s B

/-- A positive definite two-variable quadratic is minimized by Cramer's rule. -/
theorem quad_min {E0 i j a b d t r : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b * b) :
    E0 + 2 * ((b * j - d * i) / (a * d - b * b)) * i +
        2 * ((b * i - a * j) / (a * d - b * b)) * j +
        ((b * j - d * i) / (a * d - b * b)) ^ 2 * a +
        2 * ((b * j - d * i) / (a * d - b * b)) * ((b * i - a * j) / (a * d - b * b)) * b +
        ((b * i - a * j) / (a * d - b * b)) ^ 2 * d ≤
      E0 + 2 * t * i + 2 * r * j + t ^ 2 * a + 2 * t * r * b + r ^ 2 * d := by
  have hΔ' : a * d - b * b ≠ 0 := ne_of_gt hΔ
  generalize ht0 : (b * j - d * i) / (a * d - b * b) = t0
  generalize hr0 : (b * i - a * j) / (a * d - b * b) = r0
  have hX : (a * d - b * b) * (a * d - b * b)⁻¹ = 1 := mul_inv_cancel₀ hΔ'
  have s1 : a * t0 + b * r0 + i = 0 := by
    rw [← ht0, ← hr0, div_eq_mul_inv, div_eq_mul_inv]; linear_combination (-i) * hX
  have s2 : b * t0 + d * r0 + j = 0 := by
    rw [← ht0, ← hr0, div_eq_mul_inv, div_eq_mul_inv]; linear_combination (-j) * hX
  have hi : i = -(a * t0 + b * r0) := by linarith
  have hj : j = -(b * t0 + d * r0) := by linarith
  have h2 : a * (a * (t - t0) ^ 2 + 2 * b * (t - t0) * (r - r0) + d * (r - r0) ^ 2) =
      (a * (t - t0) + b * (r - r0)) ^ 2 + (a * d - b * b) * (r - r0) ^ 2 := by ring
  have h3 : 0 ≤ a * (a * (t - t0) ^ 2 + 2 * b * (t - t0) * (r - r0) + d * (r - r0) ^ 2) := by
    rw [h2]; positivity
  have hq := (mul_nonneg_iff_of_pos_left ha).1 h3
  rw [hi, hj]
  nlinarith [hq]

/-- The weak repair beats every weak competitor once the Gram determinant is positive. -/
theorem weakRepair_le {L : List Cell} {q : Field} {K B : Cell} {s : Side}
    (hB : K.across s = some B) {u v : Field}
    (ha : 0 < inner L (circ B) (circ B))
    (hdet : 0 < inner L (circ B) (circ B) * inner L (split s B) (split s B) -
      inner L (circ B) (split s B) * inner L (circ B) (split s B))
    (hu : WeakTied K s B u) (hc : Competitor K s B u v) (hv : WeakTied K s B v) :
    energy L (weakRepair L q s B u) q ≤ energy L v q := by
  obtain ⟨t, r, rfl⟩ := weak_competitor_eq hB hu hc hv
  unfold weakRepair
  simp only
  rw [energy_add_two, energy_add_two]
  exact quad_min ha hdet

theorem tied_add {K B : Cell} {s : Side} (hB : K.across s = some B) {u : Field}
    (hu : WeakTied K s B u) (t r : ℚ) : WeakTied K s B (u + t • circ B + r • split s B) := by
  obtain ⟨hh, x0, x1, y0, y1⟩ := hu
  have hc := circ_coarse hB s
  have hs := split_coarse hB s
  obtain ⟨c0, c1⟩ := circ_near (B := B) s
  obtain ⟨s0, s1⟩ := split_near s B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, hs, c0, c1, s0, s1]
    linarith
  all_goals (cases s <;> simp [circ, split] <;> linarith)

theorem competitor_add {K B : Cell} {s : Side} (u : Field) (t r : ℚ) :
    Competitor K s B u (u + t • circ B + r • split s B) where
  frozen c σ hf := by
    simp [circ_eq_zero (fun h => hf (Or.inr (Or.inr h))), split_eq_zero hf]
  net_eq c _ := by
    have h1 := net_circ B c
    have h2 := net_split s B c
    unfold net at h1 h2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination t * h1 + r * h2

/-- `w` is a weakly tied frozen competitor of `u` with least mismatch among all of them. -/
def WeakMinimizer (L : List Cell) (q : Field) (K : Cell) (s : Side) (B : Cell) (u w : Field) :
    Prop :=
  Competitor K s B u w ∧ WeakTied K s B w ∧
    ∀ v, Competitor K s B u v → WeakTied K s B v → energy L w q ≤ energy L v q

/-- The weak repair is feasible (`competitor_add`, `tied_add`) and optimal (`weakRepair_le`). -/
theorem weakRepair_isMinimizer {L : List Cell} {q : Field} {K B : Cell} {s : Side}
    (hB : K.across s = some B) {u : Field}
    (ha : 0 < inner L (circ B) (circ B))
    (hdet : 0 < inner L (circ B) (circ B) * inner L (split s B) (split s B) -
      inner L (circ B) (split s B) * inner L (circ B) (split s B))
    (hu : WeakTied K s B u) : WeakMinimizer L q K s B u (weakRepair L q s B u) :=
  ⟨competitor_add u _ _, tied_add hB hu _ _, fun _ hc hv => weakRepair_le hB ha hdet hu hc hv⟩

theorem adj_of_sideAdj {D : ℕ} {K M : Cell} {s : Side} (h : SideAdj D K s M) : Adj D K M := by
  unfold Adj; cases s <;> simp only [h, true_or, or_true]

theorem same_level_w {D : ℕ} {K B : Cell} (h : B.l = K.l) : B.w D = K.w D := by
  unfold w; rw [h]

/-- In a balanced tiling the two children of `B` facing `K` are leaves once any child of `B`
is a leaf. -/
theorem near_mem {D : ℕ} {L : List Cell} (ht : Tiles D L) (hbal : Balanced D L) {K B M : Cell}
    {s : Side} (hK : K ∈ L) (hB : K.across s = some B) (hD : K.l < D) (hM : M ∈ L)
    (hMB : M ∈ B.children) : (near s B).1 ∈ L ∧ (near s B).2 ∈ L := by
  obtain ⟨hl, hKi, hKj, hBi, hBj, hs⟩ := across_spec hB
  have hBD : B.l < D := by omega
  have hwB := same_level_w (D := D) hl
  have hsplit := w_split hBD
  have key : ∀ (a b : Fin 2) (x y : ℕ), Contains D (B.child a b) x y →
      (∀ Q : Cell, Contains D Q x y → B.l + 2 ≤ Q.l → SideAdj D K s Q) → B.child a b ∈ L := by
    intro a b x y hcxy hadj
    have hcD : (B.child a b).l ≤ D := by simp only [child]; omega
    have hp : 2 ^ (B.l + 1) = 2 * 2 ^ B.l := by rw [pow_succ]; ring
    have hci : (B.child a b).i < 2 ^ (B.child a b).l := by
      simp only [child]; rw [hp]; have := a.isLt; rw [← hl] at hBi; omega
    have hcj : (B.child a b).j < 2 ^ (B.child a b).l := by
      simp only [child]; rw [hp]; have := b.isLt; rw [← hl] at hBj; omega
    have hxD : x < 2 ^ D := by
      have := x0_add_w_le hcD hci; unfold Contains at hcxy; omega
    have hyD : y < 2 ^ D := by
      have := y0_add_w_le hcD hcj; unfold Contains at hcxy; omega
    obtain ⟨Q, hQ, hQc⟩ := tiles_cover ht hxD hyD
    obtain ⟨cx, cy⟩ := contains_div hcxy
    have h1 := cover_level ht hBD hM hMB hQ (div_child hBD cx) (div_child_j hBD cy) hQc
    rcases Nat.lt_or_ge Q.l (B.l + 2) with h2 | h2
    · have hQl : Q.l = B.l + 1 := by omega
      have hw : Q.w D = (B.child a b).w D := by unfold w; simp only [child]; rw [hQl]
      obtain ⟨qx, qy⟩ := contains_div hQc
      have e : Q = B.child a b :=
        Cell.ext (by simp only [child]; omega) (by rw [← qx, hw, cx]) (by rw [← qy, hw, cy])
      rw [← e]; exact hQ
    · exfalso
      have := hbal Q hQ K hK (adj_symm.1 (adj_of_sideAdj (hadj Q hQc h2)))
      omega
  have hq := (B.child 0 0).w_pos D
  have cw : ∀ a b : Fin 2, (B.child a b).w D = 2 ^ (D - (B.l + 1)) := fun _ _ => rfl
  have bx : B.x0 D = B.i * K.w D := by unfold x0; rw [hwB]
  have by0 : B.y0 D = B.j * K.w D := by unfold y0; rw [hwB]
  have kx : K.x0 D = K.i * K.w D := rfl
  have ky : K.y0 D = K.j * K.w D := rfl
  cases s <;> dsimp only at hs <;> simp only [near]
  · -- west: the near children are the east column of `B`
    have hx' : B.x0 D + B.w D = K.x0 D := by rw [bx, kx, hwB, ← hs.1]; ring
    have hy' : B.y0 D = K.y0 D := by rw [by0, ky, hs.2]
    have hc : ∀ b : Fin 2, B.child 1 b ∈ L := by
      intro b
      have e := child_x0 hBD 1 b
      have f := child_y0 hBD 1 b
      rw [hsplit] at hx'
      simp only [Fin.val_one, one_mul] at e f
      rcases fin_two_val b with hb | hb <;> rw [hb] at f <;>
        simp only [zero_mul, one_mul, add_zero] at f <;>
      · refine key 1 b ((B.child 1 b).x0 D + (B.child 1 b).w D - 1) ((B.child 1 b).y0 D)
          (by have := (B.child 1 b).w_pos D; unfold Contains; omega) ?_
        intro Q hQc h2
        have d1 := w_dvd_x0 (D := D) (Q := Q) (c := Q) le_rfl
        have d2 := w_dvd_x0 (D := D) (Q := Q) (c := K) (by omega)
        have hQw := Q.w_pos D
        rw [cw] at hQc
        unfold Contains at hQc
        rw [e, f] at hQc
        simp only [SideAdj]
        rw [← hwB, hsplit]
        have hq0 : 0 < 2 ^ (D - (B.l + 1)) := Nat.two_pow_pos _
        generalize 2 ^ (D - (B.l + 1)) = q at *
        have al := aligned_le d1 d2 (by omega)
        omega
    exact ⟨hc 0, hc 1⟩
  · -- east
    have hx' : K.x0 D + K.w D = B.x0 D := by rw [bx, kx, hs.1]; ring
    have hy' : B.y0 D = K.y0 D := by rw [by0, ky, hs.2]
    have hc : ∀ b : Fin 2, B.child 0 b ∈ L := by
      intro b
      have e := child_x0 hBD 0 b
      have f := child_y0 hBD 0 b
      simp only [Fin.val_zero, zero_mul, add_zero] at e f
      rcases fin_two_val b with hb | hb <;> rw [hb] at f <;>
        simp only [zero_mul, one_mul, add_zero] at f <;>
      · refine key 0 b ((B.child 0 b).x0 D) ((B.child 0 b).y0 D)
          (by have := (B.child 0 b).w_pos D; unfold Contains; omega) ?_
        intro Q hQc h2
        have d1 := w_dvd_x0 (D := D) (Q := Q) (c := Q) le_rfl
        have d2 := w_dvd_x0 (D := D) (Q := Q) (c := B.child 0 b) (by simp only [child]; omega)
        unfold Contains at hQc
        have al := aligned_eq d1 d2 hQc.1 hQc.2.1
        simp only [e, f] at hQc al
        simp only [SideAdj]
        rw [← hwB, hsplit]
        have hq0 : 0 < 2 ^ (D - (B.l + 1)) := Nat.two_pow_pos _
        generalize 2 ^ (D - (B.l + 1)) = q at *
        omega
    exact ⟨hc 0, hc 1⟩
  · -- south: the near children are the north row of `B`
    have hy' : B.y0 D + B.w D = K.y0 D := by rw [by0, ky, hwB, ← hs.2]; ring
    have hx' : B.x0 D = K.x0 D := by rw [bx, kx, hs.1]
    have hc : ∀ a : Fin 2, B.child a 1 ∈ L := by
      intro a
      have e := child_x0 hBD a 1
      have f := child_y0 hBD a 1
      rw [hsplit] at hy'
      simp only [Fin.val_one, one_mul] at e f
      rcases fin_two_val a with ha | ha <;> rw [ha] at e <;>
        simp only [zero_mul, one_mul, add_zero] at e <;>
      · refine key a 1 ((B.child a 1).x0 D) ((B.child a 1).y0 D + (B.child a 1).w D - 1)
          (by have := (B.child a 1).w_pos D; unfold Contains; omega) ?_
        intro Q hQc h2
        have d1 := w_dvd_y0 (D := D) (Q := Q) (c := Q) le_rfl
        have d2 := w_dvd_y0 (D := D) (Q := Q) (c := K) (by omega)
        have hQw := Q.w_pos D
        rw [cw] at hQc
        unfold Contains at hQc
        rw [e, f] at hQc
        simp only [SideAdj]
        rw [← hwB, hsplit]
        have hq0 : 0 < 2 ^ (D - (B.l + 1)) := Nat.two_pow_pos _
        generalize 2 ^ (D - (B.l + 1)) = q at *
        have al := aligned_le d1 d2 (by omega)
        omega
    exact ⟨hc 0, hc 1⟩
  · -- north
    have hy' : K.y0 D + K.w D = B.y0 D := by rw [by0, ky, hs.2]; ring
    have hx' : B.x0 D = K.x0 D := by rw [bx, kx, hs.1]
    have hc : ∀ a : Fin 2, B.child a 0 ∈ L := by
      intro a
      have e := child_x0 hBD a 0
      have f := child_y0 hBD a 0
      simp only [Fin.val_zero, zero_mul, add_zero] at e f
      rcases fin_two_val a with ha | ha <;> rw [ha] at e <;>
        simp only [zero_mul, one_mul, add_zero] at e <;>
      · refine key a 0 ((B.child a 0).x0 D) ((B.child a 0).y0 D)
          (by have := (B.child a 0).w_pos D; unfold Contains; omega) ?_
        intro Q hQc h2
        have d1 := w_dvd_y0 (D := D) (Q := Q) (c := Q) le_rfl
        have d2 := w_dvd_y0 (D := D) (Q := Q) (c := B.child a 0) (by simp only [child]; omega)
        unfold Contains at hQc
        have al := aligned_eq d1 d2 hQc.2.2.1 hQc.2.2.2
        simp only [e, f] at hQc al
        simp only [SideAdj]
        rw [← hwB, hsplit]
        have hq0 : 0 < 2 ^ (D - (B.l + 1)) := Nat.two_pow_pos _
        generalize 2 ^ (D - (B.l + 1)) = q at *
        omega
    exact ⟨hc 0, hc 1⟩

/-- H2, the true fix. If `Tiles D L` and `Balanced D L` hold and the side `s` of the leaf `K` meets
a strictly finer leaf, then the square across exists, both near children are leaves, and a
five-cell chart exists iff both far siblings are leaves. -/
theorem chart_exists_iff {D : ℕ} {L : List Cell} (ht : Tiles D L) (hbal : Balanced D L)
    {K : Cell} {s : Side} (hh : HangingFace D L K s) :
    ∃ B, K.across s = some B ∧ (near s B).1 ∈ L ∧ (near s B).2 ∈ L ∧
      (Chart L K s ↔ (far s B).1 ∈ L ∧ (far s B).2 ∈ L) := by
  obtain ⟨hK, M, hM, hlt, hadj⟩ := hh
  have hle := hbal M hM K hK (adj_symm.1 (adj_of_sideAdj hadj))
  have hMl : M.l = K.l + 1 := by omega
  have hMD := (ht.1 M hM).1
  have hD : K.l < D := by omega
  obtain ⟨-, hKi, hKj⟩ := ht.1 K hK
  obtain ⟨-, hMi, hMj⟩ := ht.1 M hM
  have hq := Nat.two_pow_pos (D - (K.l + 1))
  have hKw := w_split hD
  have hMw : M.w D = 2 ^ (D - (K.l + 1)) := by unfold w; rw [hMl]
  have hp : 2 ^ (K.l + 1) = 2 * 2 ^ K.l := by rw [pow_succ]; ring
  rw [hMl, hp] at hMi hMj
  have mx : M.x0 D = M.i * 2 ^ (D - (K.l + 1)) := by unfold x0; rw [hMw]
  have my : M.y0 D = M.j * 2 ^ (D - (K.l + 1)) := by unfold y0; rw [hMw]
  have kx : K.x0 D = (2 * K.i) * 2 ^ (D - (K.l + 1)) := by unfold x0; rw [hKw]; ring
  have ky : K.y0 D = (2 * K.j) * 2 ^ (D - (K.l + 1)) := by unfold y0; rw [hKw]; ring
  -- locate `M` as a child of the square across `s`
  obtain ⟨B, hB, hMB⟩ : ∃ B, K.across s = some B ∧ M ∈ B.children := by
    cases s <;> unfold SideAdj at hadj <;> rw [mx, my, kx, ky, hKw, hMw] at hadj
    · obtain ⟨e, o1, o2⟩ := hadj
      have ei : M.i + 1 = 2 * K.i := Nat.eq_of_mul_eq_mul_right hq (by rw [← e]; ring)
      have j1 : 2 * K.j < M.j + 1 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ (D - (K.l + 1))) (by linarith)
      have j2 : M.j < 2 * K.j + 2 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ (D - (K.l + 1))) (by linarith)
      refine ⟨⟨K.l, K.i - 1, K.j⟩, across_of_spec rfl (by dsimp only; omega) (by dsimp only; omega) hKi hKj (by dsimp only; omega),
        mem_children.2 ⟨1, ⟨M.j % 2, by omega⟩, Cell.ext (by simp only [child]; omega)
          (by simp only [child]; omega) (by simp only [child]; omega)⟩⟩
    · obtain ⟨e, o1, o2⟩ := hadj
      have ei : M.i = 2 * K.i + 2 := Nat.eq_of_mul_eq_mul_right hq (by rw [← e]; ring)
      have j1 : 2 * K.j < M.j + 1 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ (D - (K.l + 1))) (by linarith)
      have j2 : M.j < 2 * K.j + 2 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ (D - (K.l + 1))) (by linarith)
      refine ⟨⟨K.l, K.i + 1, K.j⟩, across_of_spec rfl (by dsimp only; omega) (by dsimp only; omega) hKi hKj (by dsimp only; omega),
        mem_children.2 ⟨0, ⟨M.j % 2, by omega⟩, Cell.ext (by simp only [child]; omega)
          (by simp only [child]; omega) (by simp only [child]; omega)⟩⟩
    · obtain ⟨e, o1, o2⟩ := hadj
      have ej : M.j + 1 = 2 * K.j := Nat.eq_of_mul_eq_mul_right hq (by rw [← e]; ring)
      have i1 : 2 * K.i < M.i + 1 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ (D - (K.l + 1))) (by linarith)
      have i2 : M.i < 2 * K.i + 2 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ (D - (K.l + 1))) (by linarith)
      refine ⟨⟨K.l, K.i, K.j - 1⟩, across_of_spec rfl (by dsimp only; omega) (by dsimp only; omega) hKi hKj (by dsimp only; omega),
        mem_children.2 ⟨⟨M.i % 2, by omega⟩, 1, Cell.ext (by simp only [child]; omega)
          (by simp only [child]; omega) (by simp only [child]; omega)⟩⟩
    · obtain ⟨e, o1, o2⟩ := hadj
      have ej : M.j = 2 * K.j + 2 := Nat.eq_of_mul_eq_mul_right hq (by rw [← e]; ring)
      have i1 : 2 * K.i < M.i + 1 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ (D - (K.l + 1))) (by linarith)
      have i2 : M.i < 2 * K.i + 2 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ (D - (K.l + 1))) (by linarith)
      refine ⟨⟨K.l, K.i, K.j + 1⟩, across_of_spec rfl (by dsimp only; omega) (by dsimp only; omega) hKi hKj (by dsimp only; omega),
        mem_children.2 ⟨⟨M.i % 2, by omega⟩, 0, Cell.ext (by simp only [child]; omega)
          (by simp only [child]; omega) (by simp only [child]; omega)⟩⟩
  obtain ⟨n0, n1⟩ := near_mem ht hbal hK hB hD hM hMB
  refine ⟨B, hB, n0, n1, ?_⟩
  unfold Chart
  rw [hB]
  constructor
  · rintro ⟨-, B', hB', hk⟩
    cases hB'
    cases s <;> exact ⟨hk _ (by simp [far, children]), hk _ (by simp [far, children])⟩
  · rintro ⟨f0, f1⟩
    refine ⟨hK, B, rfl, ?_⟩
    intro c hc
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hc
    cases s <;> simp only [near, far] at n0 n1 f0 f1 <;>
      rcases hc with rfl | rfl | rfl | rfl <;> assumption

/-! ## Chart sums -/

theorem chartCells_nodup {K B : Cell} {s : Side} (h : K.across s = some B) :
    (chartCells K s).Nodup := by
  have hK := ne_child_of_across h
  simp [chartCells, h, children, hK]

/-- H4 for chart sums. With every level at most `D` and `Separated D L`, the sum of the chart
mismatches is at most four times the mismatch over `L`. -/
theorem chartEnergySum_le_four {D : ℕ} {L : List Cell} (hlev : ∀ c ∈ L, c.l ≤ D)
    (hsep : Separated D L) (u q : Field) : chartEnergySum L u q ≤ 4 * energy L u q := by
  classical
  let e : Cell → ℚ := fun c => side c ^ 2 * meanSq fun s => u c s - q c s
  have e0 : ∀ c, 0 ≤ e c := fun c => mul_nonneg (sq_nonneg _) (meanSq_nonneg _)
  let C := (charts L).toFinset
  have h1 : chartEnergySum L u q = ∑ p ∈ C, ∑ c ∈ (chartCells p.1 p.2).toFinset, e c := by
    unfold chartEnergySum
    rw [← List.sum_toFinset _ (show (charts L).Nodup from List.nodup_dedup _)]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨-, B, hB, -⟩ := mem_charts.1 (List.mem_toFinset.1 hp)
    rw [List.sum_toFinset _ (chartCells_nodup hB)]
    rfl
  have mem : ∀ p ∈ C, ∀ c ∈ chartCells p.1 p.2, c ∈ L := by
    intro p hp c hc
    obtain ⟨hK, B, hB, hk⟩ := mem_charts.1 (List.mem_toFinset.1 hp)
    rcases mem_chartCells.1 hc with rfl | ⟨B', hB', hcB⟩
    · exact hK
    · rw [hB] at hB'; cases hB'; exact hk c hcB
  have h2 : ∑ p ∈ C, ∑ c ∈ (chartCells p.1 p.2).toFinset, e c =
      ∑ c ∈ L.toFinset, ∑ _p ∈ C.filter (fun p => c ∈ chartCells p.1 p.2), e c := by
    refine Finset.sum_comm' fun p c => ?_
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset]
    constructor
    · rintro ⟨hp, hc⟩
      exact ⟨⟨hp, hc⟩, List.mem_toFinset.2 (mem p (List.mem_toFinset.2 hp) c hc)⟩
    · rintro ⟨⟨hp, hc⟩, -⟩; exact ⟨hp, hc⟩
  have h3 : ∀ c ∈ L.toFinset,
      ∑ _p ∈ C.filter (fun p => c ∈ chartCells p.1 p.2), e c = multiplicity L c * e c := by
    intro c _
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 2
    unfold multiplicity
    congr 1
    ext p
    simp only [C, Finset.mem_filter, List.mem_toFinset, mem_charts, Finset.mem_product,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨h, hc⟩; exact ⟨h.1, h, hc⟩
    · rintro ⟨-, h, hc⟩; exact ⟨h, hc⟩
  have h4 : ∑ c ∈ L.toFinset, e c ≤ energy L u q := by
    unfold energy
    rw [Finset.sum_list_map_count]
    refine Finset.sum_le_sum fun c hc => ?_
    have := List.one_le_count_iff.2 (List.mem_toFinset.1 hc)
    rw [nsmul_eq_mul]
    nlinarith [e0 c, show (1 : ℚ) ≤ (List.count c L : ℚ) by exact_mod_cast this]
  rw [h1, h2, Finset.sum_congr rfl h3]
  calc ∑ c ∈ L.toFinset, (multiplicity L c : ℚ) * e c ≤ ∑ c ∈ L.toFinset, 4 * e c :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast chart_multiplicity_le_four hlev hsep c) (e0 c)
    _ ≤ 4 * energy L u q := by rw [← Finset.mul_sum]; linarith

/-- A tiling repeats no leaf: a repeated leaf would contain its corner point twice. -/
theorem tiles_nodup {D : ℕ} {L : List Cell} (ht : Tiles D L) : L.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro c
  by_contra h
  have hc : c ∈ L := List.one_le_count_iff.1 (by omega)
  obtain ⟨hl, hi, hj⟩ := ht.1 c hc
  have hw := c.w_pos D
  have hx : c.x0 D < 2 ^ D := by have := x0_add_w_le hl hi; omega
  have hy : c.y0 D < 2 ^ D := by have := y0_add_w_le hl hj; omega
  have hcon : Contains D c (c.x0 D) (c.y0 D) := by unfold Contains; omega
  have e := ht.2 _ hx _ hy
  have := List.count_filter (l := L) (a := c) (p := fun d => decide (Contains D d (c.x0 D) (c.y0 D)))
    (by simpa using hcon)
  have := List.count_le_length (a := c)
    (l := L.filter fun d => decide (Contains D d (c.x0 D) (c.y0 D)))
  omega

end Navier.HangingFaceFlux.Quadtree
