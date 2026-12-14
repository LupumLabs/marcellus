import Navier.HangingFaceFlux.NineCell.Octree

/-! N8a on octree leaves. A `Flux` carries one rational positive coordinate normal per cube face;
`energy` weights a cube of side `h` by `h³` and each axis by `(f² + f l + l²) / 3`, as `Patch`
does. A `Competitor` of a chart changes only its `Released` faces and keeps the chart ties and
sources of the zero field. The witness `chartwise_optimal_not_global` has every leaf in a chart,
as the planar `Quadtree.chartwise_optimal_not_global` has. Zero minimizes the
energy against `checkerCurl` among the competitors of every chart, while `checkerCurl`, with the
ties, sources and boundary normals of zero, has energy `0` against itself and zero has `4/3`. The
joint one-ring constant is not treated here. -/

namespace Navier.HangingFaceFlux.NineCell.Octree

open Cube

/-- Positive coordinate normals on the six faces of every cube. -/
abbrev Flux := Cube → Fin 6 → ℚ

def side (K : Cube) : ℚ := 1 / 2 ^ K.l

theorem faceIx_lt (t : Fin 3) (e : Fin 2) : 2 * t.val + e.val < 6 := by omega

def faceIx (t : Fin 3) (e : Fin 2) : Fin 6 := ⟨2 * t + e, faceIx_lt t e⟩

def partner : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

def cellSq (f : Fin 6 → ℚ) : ℚ := ∑ t : Fin 3,
  (f (faceIx t 0) ^ 2 + f (faceIx t 0) * f (faceIx t 1) + f (faceIx t 1) ^ 2) / 3

/-- Squared mismatch over the cubes of `L`, each counted as often as it occurs. -/
def energy (L : List Cube) (u q : Flux) : ℚ :=
  (L.map fun K => side K ^ 3 * cellSq fun f => u K f - q K f).sum

/-- Normal continuity on every face shared by two leaves. -/
def Strong (D : ℕ) (L : List Cube) (u : Flux) : Prop :=
  ∀ K ∈ L, ∀ M ∈ L, ∀ t e, OnFace D K t e M → u K (faceIx t e) = u M (faceIx t (1 - e))

instance (D : ℕ) (L : List Cube) (u : Flux) : Decidable (Strong D L u) := by
  unfold Strong; infer_instance

def Sourceless (L : List Cube) (u : Flux) : Prop :=
  ∀ K ∈ L, ∑ t : Fin 3, (u K (faceIx t 1) - u K (faceIx t 0)) = 0

instance (L : List Cube) (u : Flux) : Decidable (Sourceless L u) := by
  unfold Sourceless; infer_instance

/-- Zero normals on the faces meeting no leaf. -/
def BoundaryZero (D : ℕ) (L : List Cube) (u : Flux) : Prop :=
  ∀ K ∈ L, ∀ t e, (∀ M ∈ L, ¬ OnFace D K t e M) → u K (faceIx t e) = 0

instance (D : ℕ) (L : List Cube) (u : Flux) : Decidable (BoundaryZero D L u) := by
  unfold BoundaryZero; infer_instance

/-- Bit of the child `K` of `B` along axis `s` (`bitOf_child`). For a `K` that is not a child of `B`
the value has no meaning; every use requires `K ∈ B.children`. -/
def bitOf (B K : Cube) (s : Fin 3) : ℕ := ![K.i - 2 * B.i, K.j - 2 * B.j, K.k - 2 * B.k] s

theorem bitOf_child (B : Cube) (a b e : Fin 2) :
    bitOf B (B.child a b e) 0 = a ∧ bitOf B (B.child a b e) 1 = b ∧
      bitOf B (B.child a b e) 2 = e := by
  simp [bitOf, Cube.child]

/-- Faces of the children of `B` inside `B`, or on its face `(t, 1 - e)` toward the coarse cube. -/
def ReleasedIn (B : Option Cube) (t : Fin 3) (e : Fin 2) (K : Cube) (f : Fin 6) : Prop :=
  match B with
  | none => False
  | some B => K ∈ B.children ∧
      ∃ s e', f = faceIx s e' ∧ ((e' : ℕ) ≠ bitOf B K s ∨ (s = t ∧ e' = 1 - e))

instance (B : Option Cube) (t : Fin 3) (e : Fin 2) (K : Cube) (f : Fin 6) :
    Decidable (ReleasedIn B t e K f) := by
  cases B <;> unfold ReleasedIn <;> infer_instance

/-- The released faces of the chart `(K₀, t, e)`: the coarse face and the faces of the children of
the cube across that lie inside it or face `K₀`. -/
def Released (p : Cube × Fin 3 × Fin 2) (K : Cube) (f : Fin 6) : Prop :=
  (K = p.1 ∧ f = faceIx p.2.1 p.2.2) ∨ ReleasedIn (p.1.across p.2.1 p.2.2) p.2.1 p.2.2 K f

instance (p : Cube × Fin 3 × Fin 2) (K : Cube) (f : Fin 6) : Decidable (Released p K f) := by
  unfold Released; infer_instance

/-- Coefficients of the linear form `v ↦` cross term of the mismatch against `q` on cube `K`. -/
def massCoeff (q : Flux) (K : Cube) (f : Fin 6) : ℚ :=
  side K ^ 3 * (2 * q K f + q K (partner f)) / 6

theorem cellSq_sub (v q : Fin 6 → ℚ) : cellSq (fun f => v f - q f) =
    cellSq v + cellSq q - 2 * ∑ f, (2 * q f + q (partner f)) / 6 * v f := by
  have f00 : faceIx 0 0 = 0 := rfl
  have f01 : faceIx 0 1 = 1 := rfl
  have f10 : faceIx 1 0 = 2 := rfl
  have f11 : faceIx 1 1 = 3 := rfl
  have f20 : faceIx 2 0 = 4 := rfl
  have f21 : faceIx 2 1 = 5 := rfl
  have p0 : partner 0 = 1 := rfl
  have p1 : partner 1 = 0 := rfl
  have p2 : partner 2 = 3 := rfl
  have p3 : partner 3 = 2 := rfl
  have p4 : partner 4 = 5 := rfl
  have p5 : partner 5 = 4 := rfl
  simp only [cellSq, Fin.sum_univ_three, Fin.sum_univ_six, f00, f01, f10, f11, f20, f21, p0, p1,
    p2, p3, p4, p5]
  ring

/-- The cross term of the mismatch of `v` against `q` over the cubes of `L`. -/
def cross (L : List Cube) (q v : Flux) : ℚ := (L.map fun K => ∑ f, massCoeff q K f * v K f).sum

theorem cellSq_nonneg (f : Fin 6 → ℚ) : 0 ≤ cellSq f := by
  unfold cellSq
  apply Finset.sum_nonneg; intro t _
  nlinarith [sq_nonneg (f (faceIx t 0) + f (faceIx t 1)), sq_nonneg (f (faceIx t 0)),
    sq_nonneg (f (faceIx t 1))]

theorem energy_nonneg (L : List Cube) (u q : Flux) : 0 ≤ energy L u q := by
  unfold energy
  apply List.sum_nonneg
  intro x hx
  obtain ⟨K, _, rfl⟩ := List.mem_map.1 hx
  have hs : 0 ≤ side K ^ 3 := by unfold side; positivity
  exact mul_nonneg hs (cellSq_nonneg _)

theorem energy_eq_cross (L : List Cube) (q v : Flux) :
    energy L v q = energy L (fun _ _ => 0) q + energy L v (fun _ _ => 0) - 2 * cross L q v := by
  induction L with
  | nil => simp [energy, cross]
  | cons K L ih =>
    simp only [energy, cross, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have e1 := cellSq_sub (v K) (q K)
    have a : (cellSq fun f => 0 - q K f) = cellSq (q K) := by
      unfold cellSq; congr 1; funext t; ring
    have b : (cellSq fun f => v K f - 0) = cellSq (v K) := by simp only [sub_zero]
    have hc : ∑ f, massCoeff q K f * v K f =
        side K ^ 3 * ∑ f, (2 * q K f + q K (partner f)) / 6 * v K f := by
      rw [Finset.mul_sum]; congr 1; funext f; unfold massCoeff; ring
    rw [e1, a, b, hc]
    ring

/-! ## Sparse rows on octree fields -/

/-- A sparse linear form on octree fields: cube, face, coefficient. -/
abbrev ORow := List (Cube × Fin 6 × ℚ)

def ORow.eval (r : ORow) (v : Flux) : ℚ := (r.map fun x => x.2.2 * v x.1 x.2.1).sum

def ORow.coeff (r : ORow) (K : Cube) (f : Fin 6) : ℚ :=
  ((r.filter fun x => decide (x.1 = K ∧ x.2.1 = f)).map fun x => x.2.2).sum

/-- The row `r` with every coefficient multiplied by `m`. -/
def ORow.scale (m : ℚ) (r : ORow) : ORow := r.map fun x => (x.1, x.2.1, m * x.2.2)

/-- The combination of the rows of `cert` with their multipliers, as one row. -/
def combo (cert : List (ℚ × ORow)) : ORow := cert.flatMap fun c => c.2.scale c.1

theorem eval_combo (cert : List (ℚ × ORow)) (v : Flux) (h : ∀ c ∈ cert, ORow.eval c.2 v = 0) :
    ORow.eval (combo cert) v = 0 := by
  induction cert with
  | nil => simp [combo, ORow.eval]
  | cons c cert ih =>
    have hs : ORow.eval (c.2.scale c.1) v = c.1 * ORow.eval c.2 v := by
      simp only [ORow.eval, ORow.scale, List.map_map, Function.comp_def]
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro x _
      ring
    have hc : ORow.eval (combo (c :: cert)) v =
        ORow.eval (c.2.scale c.1) v + ORow.eval (combo cert) v := by
      simp [combo, ORow.eval, List.flatMap_cons, List.map_append, List.sum_append]
    rw [hc, hs, h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    ring

theorem sum_coeff_eq_eval (S : Finset Cube) (r : ORow) (hr : ∀ x ∈ r, x.1 ∈ S) (v : Flux) :
    ∑ K ∈ S, ∑ f, ORow.coeff r K f * v K f = ORow.eval r v := by
  induction r with
  | nil => simp [ORow.coeff, ORow.eval]
  | cons x r ih =>
    obtain ⟨M, g, c⟩ := x
    have hM : M ∈ S := hr _ List.mem_cons_self
    have ih' := ih fun y hy => hr y (List.mem_cons_of_mem _ hy)
    have hsplit : ∀ K f, ORow.coeff ((M, g, c) :: r) K f * v K f =
        (if M = K ∧ g = f then c * v K f else 0) + ORow.coeff r K f * v K f := by
      intro K f
      simp only [ORow.coeff, List.filter_cons]
      by_cases h : M = K ∧ g = f
      · simp only [h, and_self, decide_true, if_true, List.map_cons, List.sum_cons]; ring
      · simp [h]
    simp only [hsplit, Finset.sum_add_distrib, ih']
    simp only [ORow.eval, List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.sum_eq_single M]
    · simp
    · intro K _ hK
      simp [Ne.symm hK]
    · intro h; exact absurd hM h

/-- If at the cubes of `L` on `S` the mass coefficients of `q` equal the coefficients of the row
`R`, every cube of `R` lies in `L`, `L` has no repeats, `v` vanishes off `S`, and `R` vanishes at
`v`, then `cross L q v = 0`. -/
theorem cross_eq_zero_of_row (L : List Cube) (hL : L.Nodup) (q v : Flux)
    (S : Cube → Fin 6 → Prop) (R : ORow) (hcube : ∀ x ∈ R, x.1 ∈ L)
    (hmc : ∀ K ∈ L, ∀ f, S K f → massCoeff q K f = ORow.coeff R K f)
    (hv : ∀ K f, ¬ S K f → v K f = 0) (hR : ORow.eval R v = 0) : cross L q v = 0 := by
  classical
  rw [cross, ← List.sum_toFinset _ hL, ← hR,
    ← sum_coeff_eq_eval _ R (fun x hx => List.mem_toFinset.mpr (hcube x hx)) v]
  refine Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun f _ => ?_
  by_cases hS : S K f
  · rw [hmc K (List.mem_toFinset.mp hK) f hS]
  · rw [hv K f hS, mul_zero, mul_zero]

/-! ## Frozen strong competitors -/

def tieRow (a : Cube) (fa : Fin 6) (b : Cube) (fb : Fin 6) : ORow := [(a, fa, 1), (b, fb, -1)]

/-- The net normal sum of a cube. -/
def netRow (M : Cube) : ORow :=
  [(M, 1, 1), (M, 0, -1), (M, 3, 1), (M, 2, -1), (M, 5, 1), (M, 4, -1)]

def axes : List (Fin 3) := [0, 1, 2]

/-- The cube of the same level after `c` along axis `s`; it may leave the unit cube. On a child of
`B` with bit `0` along `s` it is the sibling with bit `1` (`step_child`), the only use. -/
def step (c : Cube) : Fin 3 → Cube
  | 0 => ⟨c.l, c.i + 1, c.j, c.k⟩
  | 1 => ⟨c.l, c.i, c.j + 1, c.k⟩
  | 2 => ⟨c.l, c.i, c.j, c.k + 1⟩

theorem step_child (B : Cube) (b e : Fin 2) : step (B.child 0 b e) 0 = B.child 1 b e ∧
    step (B.child b 0 e) 1 = B.child b 1 e ∧ step (B.child b e 0) 2 = B.child b e 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [step, Cube.child]

/-- The rows of the chart `p` across `B`: the coarse face of `p.1` against the face of each
facing child, each face shared inside `B` against its other side, and the net normal sum of each
of the nine chart cells. It is meant for `p.1.across p.2.1 p.2.2 = some B`, which every theorem
about it assumes. -/
def chartRows (p : Cube × Fin 3 × Fin 2) (B : Cube) : List ORow :=
  ((B.children.filter fun c => bitOf B c p.2.1 = 1 - (p.2.2 : ℕ)).map fun c =>
    tieRow p.1 (faceIx p.2.1 p.2.2) c (faceIx p.2.1 (1 - p.2.2))) ++
  (B.children.flatMap fun c => (axes.filter fun s => bitOf B c s = 0).map fun s =>
    tieRow c (faceIx s 1) (step c s) (faceIx s 0)) ++
  (p.1 :: B.children).map netRow

/-- A frozen strong competitor of the zero field for the chart `p` across `B`: it vanishes off the
`Released` faces of `p`, and every row of `chartRows p B` vanishes at it, so its coarse normal
equals each facing child normal, its normals agree on the faces shared inside `B`, and its net
normal sum is zero, the source of the zero field, on the nine chart cells. It is meant for
`p.1.across p.2.1 p.2.2 = some B`, which every theorem about it assumes. -/
def Competitor (p : Cube × Fin 3 × Fin 2) (B : Cube) (v : Flux) : Prop :=
  (∀ K f, ¬ Released p K f → v K f = 0) ∧ ∀ r ∈ chartRows p B, ORow.eval r v = 0

/-- The cells of the chart `p`. -/
def chartCells (p : Cube × Fin 3 × Fin 2) : List Cube :=
  match p.1.across p.2.1 p.2.2 with
  | some B => p.1 :: B.children
  | none => [p.1]

theorem across_level {c B : Cube} {t : Fin 3} {e : Fin 2} (h : c.across t e = some B) :
    B.l = c.l := (Cube.across_spec h).1

theorem mem_children_level {B c : Cube} (h : c ∈ B.children) : c.l = B.l + 1 := by
  simp only [Cube.children, Cube.child, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The faces of the children of `B` that lie inside `B`. -/
def Inside (B K : Cube) (f : Fin 6) : Prop :=
  K ∈ B.children ∧ ∃ s e', f = faceIx s e' ∧ (e' : ℕ) ≠ bitOf B K s

instance (B K : Cube) (f : Fin 6) : Decidable (Inside B K f) := by unfold Inside; infer_instance

/-- A `Competitor` of the chart `p` across `B` vanishes off the faces inside `B`: its source rows
and ties force its coarse normal and the facing child normals to zero. -/
theorem competitor_inside {p : Cube × Fin 3 × Fin 2} {B : Cube}
    (hB : p.1.across p.2.1 p.2.2 = some B) {v : Flux} (hv : Competitor p B v) :
    ∀ K f, ¬ Inside B K f → v K f = 0 := by
  obtain ⟨K₀, t, e⟩ := p
  simp only at hB
  have hK₀ : K₀ ∉ B.children := fun h => by
    have h1 := mem_children_level h
    have h2 := across_level hB
    omega
  have h0 : ∀ f, f ≠ faceIx t e → v K₀ f = 0 := fun f hf => hv.1 K₀ f (by
    simp only [Released, hB, ReleasedIn]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hf h
    · exact hK₀ h)
  have hnet : ORow.eval (netRow K₀) v = 0 := hv.2 _ (by simp [chartRows])
  have hall : ∀ f, v K₀ f = if f = faceIx t e then v K₀ (faceIx t e) else 0 := by
    intro f
    split_ifs with h
    · rw [h]
    · exact h0 f h
  have hface : v K₀ (faceIx t e) = 0 := by
    simp only [netRow, ORow.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hnet
    rw [hall 0, hall 1, hall 2, hall 3, hall 4, hall 5] at hnet
    fin_cases t <;> fin_cases e <;> simp [faceIx, Fin.ext_iff] at hnet ⊢ <;> linarith
  intro K f hK
  by_cases hrel : Released (K₀, t, e) K f
  · simp only [Released, hB, ReleasedIn] at hrel
    rcases hrel with ⟨rfl, rfl⟩ | ⟨hc, s', e', rfl, hse⟩
    · exact hface
    · have hbit : (e' : ℕ) = bitOf B K s' := by
        by_contra hne
        exact hK ⟨hc, s', e', rfl, hne⟩
      rcases hse with hne | ⟨rfl, rfl⟩
      · exact absurd hbit hne
      · have hfilter : bitOf B K s' = 1 - (e : ℕ) := by
          rw [← hbit]; fin_cases e <;> rfl
        have htie := hv.2 (tieRow K₀ (faceIx s' e) K (faceIx s' (1 - e))) (by
          simp only [chartRows, List.mem_append, List.mem_map, List.mem_filter]
          exact Or.inl (Or.inl ⟨K, ⟨hc, by simpa using hfilter⟩, rfl⟩))
        simp only [tieRow, ORow.eval, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at htie
        linarith
  · exact hv.1 K f hrel

theorem chartCells_subset {L : List Cube} {p : Cube × Fin 3 × Fin 2} (hp : p ∈ charts L) :
    ∀ K ∈ chartCells p, K ∈ L := by
  have hc : Chart L p.1 p.2.1 p.2.2 := by
    unfold charts at hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  obtain ⟨hK, B, hB, hkids⟩ := hc
  intro K hK'
  unfold chartCells at hK'
  rw [hB] at hK'
  rcases List.mem_cons.mp hK' with rfl | h
  · exact hK
  · exact hkids K h

/-! ## The witness -/

/-- Level one with the four cubes of even index sum refined. -/
def checkerMesh : List Cube :=
  refine (refine (refine (refine (uniform 1) ⟨1, 0, 0, 0⟩) ⟨1, 1, 1, 0⟩) ⟨1, 1, 0, 1⟩) ⟨1, 0, 1, 1⟩

/-- Nonzero normals of the target on the leaves of `checkerMesh`, keyed by `faceKey`. -/
def checkerTable : List (ℕ × ℚ) := [
  (480, 2), (483, 2), (409, -2), (410, -2), (769, 1), (771, -1), (864, 1), (865, 2), (867, -1),
  (793, 1), (794, -1), (795, -2), (888, 1), (889, 2), (890, -1), (891, -2), (775, 1), (777, -1),
  (870, 1), (871, 2), (873, -1), (799, 1), (800, -1), (801, -2), (894, 1), (895, 2), (896, -1),
  (897, -2), (1008, -2), (1009, -1), (1010, 2), (1011, 1), (1104, -1), (1106, 2), (1107, 1),
  (1032, -2), (1033, -1), (1034, 1), (1128, -1), (1130, 1), (1014, -2), (1015, -1), (1016, 2),
  (1017, 1), (1110, -1), (1112, 2), (1113, 1), (1038, -2), (1039, -1), (1040, 1), (1134, -1),
  (1136, 1)]

def checkerMu : List (Cube × List ℚ) := [
  (⟨1, 0, 0, 0⟩, [1/192, -1/192, 0, 1/96, 1/64, -1/96, -1/64, 0, 1/192, -1/192, 1/96, -1/96, 0,
    -1/64, 1/64, 0, 0, -1/64, 1/64, 0]),
  (⟨1, 1, 1, 0⟩, [-1/96, 1/96, 0, -1/192, -1/64, 1/192, 1/64, 0, -1/96, 1/96, -1/192, 1/192, 0,
    1/64, -1/64, 0, 0, 1/64, -1/64, 0]),
  (⟨1, 1, 0, 1⟩, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨1, 0, 1, 1⟩, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

/-- A numeric key of a face. Keys can collide once an index reaches `4`; `faceKey_inj` separates
cubes whose three indices are below `4`, which covers the leaves of `checkerMesh`. -/
def faceKey (K : Cube) (f : Fin 6) : ℕ := 6 * (K.l * 64 + K.i * 16 + K.j * 4 + K.k) + f.val

theorem faceKey_inj {K K' : Cube} {f f' : Fin 6} (hK : K.i < 4 ∧ K.j < 4 ∧ K.k < 4)
    (hK' : K'.i < 4 ∧ K'.j < 4 ∧ K'.k < 4) (h : faceKey K f = faceKey K' f') :
    K = K' ∧ f = f' := by
  unfold faceKey at h
  have hf := f.isLt
  have hf' := f'.isLt
  obtain ⟨l, i, j, k⟩ := K
  obtain ⟨l', i', j', k'⟩ := K'
  simp only at hK hK' h
  refine ⟨?_, Fin.ext (by omega)⟩
  simp only [Cube.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Control: at index `4` two level-three cubes share a key. -/
example : faceKey ⟨3, 0, 0, 4⟩ 0 = faceKey ⟨3, 0, 1, 0⟩ 0 := by decide

/-- The target of `chartwise_optimal_not_global`, read through `faceKey`; it is used on the leaves
of `checkerMesh` only. -/
def checkerCurl : Flux := fun K f => (checkerTable.lookup (faceKey K f)).getD 0

/-- The internal ties and child sources of `B`, which are rows of every chart across `B`. -/
def innerRows (B : Cube) : List ORow :=
  (B.children.flatMap fun c => (axes.filter fun s => bitOf B c s = 0).map fun s =>
    tieRow c (faceIx s 1) (step c s) (faceIx s 0)) ++ B.children.map netRow

theorem innerRows_sub (p : Cube × Fin 3 × Fin 2) (B : Cube) :
    ∀ r ∈ innerRows B, r ∈ chartRows p B := by
  intro r hr
  simp only [innerRows, List.mem_append] at hr
  simp only [chartRows, List.mem_append, List.map_cons, List.mem_cons]
  rcases hr with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- The multipliers of `B`, paired with its inner rows. -/
def cert (B : Cube) : List (ℚ × ORow) := ((checkerMu.lookup B).getD []).zip (innerRows B)

/-- On the faces inside `B`, the mass coefficients of `checkerCurl` are those of the combination of
the inner rows of `B`, whose cubes are children of `B`. -/
def CertOK (B : Cube) : Prop :=
  (∀ x ∈ combo (cert B), x.1 ∈ B.children) ∧
    ∀ K ∈ B.children, ∀ f, Inside B K f →
      massCoeff checkerCurl K f = ORow.coeff (combo (cert B)) K f

instance (B : Cube) : Decidable (CertOK B) := by unfold CertOK; infer_instance

/-- The cubes refined in `checkerMesh`. -/
def checkerRefined : List Cube := [⟨1, 0, 0, 0⟩, ⟨1, 1, 1, 0⟩, ⟨1, 1, 0, 1⟩, ⟨1, 0, 1, 1⟩]

theorem certOK : ∀ B ∈ checkerRefined, CertOK B := by decide +kernel

theorem charts_across : ∀ p ∈ charts checkerMesh, ∃ B ∈ checkerRefined,
    p.1.across p.2.1 p.2.2 = some B := by
  decide +kernel

/-- `checkerMesh` has `36` leaves, no repeats, and satisfies `Tiles 2`, `Balanced 2 2`,
`Balanced 2 1` and `Balanced 2 0`; `charts` has twelve entries and every leaf lies in the
`chartCells` of a chart; for each chart `p` across `B` and every `Competitor p B v`, the `energy`
of zero against `checkerCurl` is at most that of `v`; `checkerCurl` satisfies `Strong 2`,
`Sourceless` and `BoundaryZero 2`, and has `energy` `0` against itself and `4/3` against zero. -/
theorem chartwise_optimal_not_global :
    checkerMesh.length = 36 ∧ checkerMesh.Nodup ∧ Tiles 2 checkerMesh ∧
    Balanced 2 2 checkerMesh ∧ Balanced 2 1 checkerMesh ∧ Balanced 2 0 checkerMesh ∧
    (charts checkerMesh).length = 12 ∧
    (∀ A ∈ checkerMesh, ∃ p ∈ charts checkerMesh, A ∈ chartCells p) ∧
    (∀ p ∈ charts checkerMesh, ∀ B, p.1.across p.2.1 p.2.2 = some B → ∀ v, Competitor p B v →
      energy checkerMesh (fun _ _ => 0) checkerCurl ≤ energy checkerMesh v checkerCurl) ∧
    Strong 2 checkerMesh checkerCurl ∧ Sourceless checkerMesh checkerCurl ∧
    BoundaryZero 2 checkerMesh checkerCurl ∧ energy checkerMesh checkerCurl checkerCurl = 0 ∧
    energy checkerMesh (fun _ _ => 0) checkerCurl = 4 / 3 := by
  have hnd : checkerMesh.Nodup := by decide +kernel
  have hb : Balanced 2 0 checkerMesh := by decide +kernel
  refine ⟨by decide +kernel, hnd, by decide +kernel, hb.mono (by norm_num), hb.mono (by norm_num),
    hb, by decide +kernel, by decide +kernel, fun p hp B hB v hv => ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨B', hB', hpB⟩ := charts_across p hp
  rw [hB] at hpB
  cases hpB
  have hc := certOK B hB'
  have hz := cross_eq_zero_of_row checkerMesh hnd checkerCurl v (Inside B) (combo (cert B))
    (fun x hx => chartCells_subset hp x.1 (by
      unfold chartCells; rw [hB]; exact List.mem_cons_of_mem _ (hc.1 x hx)))
    (fun K _ f hS => hc.2 K hS.1 f hS) (competitor_inside hB hv)
    (eval_combo _ v fun c hcm => hv.2 c.2 (innerRows_sub p B _ (List.of_mem_zip hcm).2))
  rw [energy_eq_cross checkerMesh checkerCurl v, hz]
  linarith [energy_nonneg checkerMesh v (fun _ _ => 0)]

end Navier.HangingFaceFlux.NineCell.Octree
