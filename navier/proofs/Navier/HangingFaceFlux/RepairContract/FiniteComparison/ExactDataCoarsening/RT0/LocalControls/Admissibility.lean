import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.Projection

/-! # Depth-one local edits on the fixed RT₀ overlay

The mutable region is computed from the leaves before each edit. Coarsening
the bottom-left parent in the two controls has a singleton constrained fiber.
Refinement admits the incoming field, which gives the unique zero-change minimizer.

The fixed half-square overlay tiles the domain by `RT0.overlay_tiles`. A mask
groups all four overlay cells of each unsplit root into its unit square and keeps
the individual half-squares of each split root. Its leaves have depths zero and one.
-/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.LocalControls

open OldOptimum (Faces)

abbrev Root := Fin 2 × Fin 2
abbrev Mask := Root → Bool

abbrev lowerLeft : Root := (0,0)

def rootOf (c : Cell) : Root :=
  let owner : Fin 4 → Fin 2 := ![0,0,1,1]
  (owner c.1, owner c.2)

abbrev Leaf := Root ⊕ Cell

/-- An overlay cell names its refined leaf, or its unit parent when unsplit. -/
def oldLeaf (m : Mask) (c : Cell) : Leaf :=
  if m (rootOf c) then .inr c else .inl (rootOf c)

def leafDepth : Leaf → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem depth_one_balanced (a b : Leaf) :
    leafDepth a ≤ leafDepth b + 1 ∧ leafDepth b ≤ leafDepth a + 1 := by
  cases a <;> cases b <;> norm_num [leafDepth]

inductive FreezeMode | parent | ring deriving DecidableEq

/-- Square coordinates and widths are in units of the overlay side length. -/
structure GridBox where
  x : ℕ
  y : ℕ
  width : ℕ

def parentBox (p : Root) : GridBox := ⟨2*p.1.val,2*p.2.val,2⟩

def leafBox : Leaf → GridBox
  | .inl p => parentBox p
  | .inr c => ⟨c.1.val,c.2.val,1⟩

/-- Face neighbors have a common supporting line and a positive tangential overlap. -/
def faceAdjacent (a b : GridBox) : Prop :=
  ((a.x + a.width = b.x ∨ b.x + b.width = a.x) ∧
    max a.y b.y < min (a.y + a.width) (b.y + b.width)) ∨
  ((a.y + a.width = b.y ∨ b.y + b.width = a.y) ∧
    max a.x b.x < min (a.x + a.width) (b.x + b.width))

instance (a b : GridBox) : Decidable (faceAdjacent a b) := by
  unfold faceAdjacent
  infer_instance

/-- In the ring contract, an old leaf is mutable when one of its atomic face
segments touches the edited parent. The whole old leaf is then mutable. -/
def Mutable (mode : FreezeMode) (m : Mask) (r : Root) (c : Cell) : Prop :=
  rootOf c = r ∨ (mode = .ring ∧ faceAdjacent (leafBox (oldLeaf m c)) (parentBox r))

instance (mode : FreezeMode) (m : Mask) (r : Root) (c : Cell) : Decidable (Mutable mode m r c) := by
  unfold Mutable
  infer_instance

def bottomMask : Mask := fun r => decide (r.2 = 0)

def rightChildMask : Mask := fun r => decide (r = (1,0))

def leftChildMask : Mask := fun r => decide (r = lowerLeft)

def coarseMask : Mask := fun _ => false

theorem ring_mutable_coarsen : ∀ c : Cell,
    Mutable .ring bottomMask lowerLeft c ↔ c.1.val < 2 ∨ c.1.val = 2 ∧ c.2.val < 2 := by
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem ring_mutable_refine : ∀ c : Cell,
    Mutable .ring rightChildMask lowerLeft c ↔ c.1.val < 2 ∨ c.1.val = 2 ∧ c.2.val < 2 := by
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem parent_mutable (m : Mask) (c : Cell) :
    Mutable .parent m lowerLeft c ↔ c.1.val < 2 ∧ c.2.val < 2 := by
  have h : ∀ d : Cell, rootOf d = lowerLeft ↔ d.1.val < 2 ∧ d.2.val < 2 := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa [Mutable] using h c

def Toggles (r : Root) (before after : Mask) : Prop :=
  after r = !before r ∧ ∀ p : Root, p ≠ r → after p = before p

instance (r : Root) (before after : Mask) : Decidable (Toggles r before after) := by
  unfold Toggles
  infer_instance

noncomputable section

/-- Every unsplit root is one actual RT₀ polynomial on its four overlay cells.
Refined roots use the shared overlay edge coefficients as their conformity. -/
def Conforms (m : Mask) (q : Edges) : Prop :=
  ∀ p : Root, m p = false → FitsParent q p.1 p.2

structure Feasible (mode : FreezeMode) (before after : Mask) (r : Root) (old next : Edges) : Prop where
  data : retained next = retained old
  conforms : Conforms after next
  frozen : ∀ c : Cell, ¬ Mutable mode before r c → faces next c = faces old c

def LeastChange (mode : FreezeMode) (before after : Mask) (r : Root) (old next : Edges) : Prop :=
  Feasible mode before after r old next ∧
    ∀ q, Feasible mode before after r old q → ‖realize next - realize old‖ ^ 2 ≤ ‖realize q - realize old‖ ^ 2

/-- A two-edit return uses the same fixed overlay for all three fields. -/
structure ClosedRun (mode : FreezeMode) (before middle : Mask) (r : Root)
    (start turn finish : Edges) : Prop where
  coarsens : Toggles r before middle ∧ before r = true
  refines : Toggles r middle before ∧ middle r = false
  initial : Conforms before start
  forward : ∀ q, LeastChange mode before middle r start q ↔ q = turn
  backward : ∀ q, LeastChange mode middle before r turn q ↔ q = finish

def bottomEdges (v : Coordinates) : Edges := curl (layoutNodes .bottom v)

/-- Coordinates are the coarse center hat, the two lower parent bubbles,
and the midpoint hat on the common vertical side of the lower parents. -/
theorem bottomNodes (v : Coordinates) : layoutNodes .bottom v =
    ![![v 0 / 4 + v 1,v 0 / 2,v 0 / 4], ![v 0 / 2 + v 3,v 0,v 0 / 2],
      ![v 0 / 4 + v 2,v 0 / 2,v 0 / 4]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem top_fits (v : Coordinates) (i : Fin 2) : FitsParent (bottomEdges v) i 1 :=
  ((layout_coordinates .bottom (layoutNodes .bottom v)).mpr ⟨v,rfl⟩) i

private def cornerFaces (sw se nw ne : ℝ) : Faces :=
  ⟨2*(nw-sw),2*(ne-se),-2*(se-sw),-2*(ne-nw)⟩

private theorem left_fits (g b : ℝ) : FitsParent (bottomEdges ![g,0,b,0]) 0 0 := by
  refine ⟨⟨0,g,0,-g⟩, ?_⟩
  intro a b'
  fin_cases a <;> fin_cases b'
  · change cornerFaces 0 0 0 (g/4+0) = halfFaces ⟨0,g,0,-g⟩ 0 0
    apply Faces.ext <;> dsimp [cornerFaces,halfFaces] <;> ring
  · change cornerFaces 0 (g/4+0) 0 (g/2) = halfFaces ⟨0,g,0,-g⟩ 0 1
    apply Faces.ext <;> dsimp [cornerFaces,halfFaces] <;> ring
  · change cornerFaces 0 0 (g/4+0) (g/2+0) = halfFaces ⟨0,g,0,-g⟩ 1 0
    apply Faces.ext <;> dsimp [cornerFaces,halfFaces] <;> ring
  · change cornerFaces (g/4+0) (g/2+0) (g/2) g = halfFaces ⟨0,g,0,-g⟩ 1 1
    apply Faces.ext <;> dsimp [cornerFaces,halfFaces] <;> ring

private theorem right_fits (g b : ℝ) : FitsParent (bottomEdges ![g,b,0,0]) 1 0 := by
  refine ⟨⟨g,0,0,g⟩, ?_⟩
  intro a b'
  fin_cases a <;> fin_cases b'
  · change cornerFaces 0 0 (g/2+0) (g/4+0) = halfFaces ⟨g,0,0,g⟩ 0 0
    apply Faces.ext <;> dsimp [cornerFaces,halfFaces] <;> ring
  · change cornerFaces (g/2+0) (g/4+0) g (g/2) = halfFaces ⟨g,0,0,g⟩ 0 1
    apply Faces.ext <;> dsimp [cornerFaces,halfFaces] <;> ring
  · change cornerFaces 0 0 (g/4+0) 0 = halfFaces ⟨g,0,0,g⟩ 1 0
    apply Faces.ext <;> dsimp [cornerFaces,halfFaces] <;> ring
  · change cornerFaces (g/4+0) 0 (g/2) 0 = halfFaces ⟨g,0,0,g⟩ 1 1
    apply Faces.ext <;> dsimp [cornerFaces,halfFaces] <;> ring

private theorem bottom_conforms (v : Coordinates) : Conforms bottomMask (bottomEdges v) := by
  rintro ⟨i,j⟩ h
  fin_cases j
  · simp [bottomMask] at h
  · exact top_fits v i

private theorem right_child_conforms (g : ℝ) : Conforms rightChildMask (bottomEdges ![g,0,0,0]) := by
  rintro ⟨i,j⟩ h
  fin_cases i <;> fin_cases j
  · exact left_fits g 0
  · exact top_fits _ _
  · simp [rightChildMask] at h
  · exact top_fits _ _

private theorem left_child_conforms (g b : ℝ) : Conforms leftChildMask (bottomEdges ![g,b,0,0]) := by
  rintro ⟨i,j⟩ h
  fin_cases i <;> fin_cases j
  · simp [leftChildMask] at h
  · exact top_fits _ _
  · exact right_fits g b
  · exact top_fits _ _

private theorem coarse_conforms (g : ℝ) : Conforms coarseMask (bottomEdges ![g,0,0,0]) := by
  rintro ⟨i,j⟩ _
  fin_cases i <;> fin_cases j
  · exact left_fits g 0
  · exact top_fits _ _
  · exact right_fits g 0
  · exact top_fits _ _

private theorem ring_grid (g s : ℝ) (i j : Fin 5) (h : (i,j) ≠ ((2,1) : Fin 5 × Fin 5)) :
    grid (layoutNodes .bottom ![g,0,0,0]) i j = grid (layoutNodes .bottom ![g,0,0,s]) i j := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [bottomNodes,grid,Matrix.cons_val]

private theorem parent_grid (g b : ℝ) (i j : Fin 5) (h : (i,j) ≠ ((1,1) : Fin 5 × Fin 5)) :
    grid (layoutNodes .bottom ![g,0,0,0]) i j = grid (layoutNodes .bottom ![g,b,0,0]) i j := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [bottomNodes,grid,Matrix.cons_val]

private theorem frozen_from_grid {v w : Nodes} (p : Fin 5 × Fin 5)
    (same : ∀ i j, (i,j) ≠ p → grid v i j = grid w i j) (c : Cell)
    (outside : ¬ (c.1.val ≤ p.1.val ∧ p.1.val ≤ c.1.val+1 ∧
      c.2.val ≤ p.2.val ∧ p.2.val ≤ c.2.val+1)) : faces (curl v) c = faces (curl w) c := by
  have corner (i j : Fin 5) (hx : c.1.val ≤ i.val ∧ i.val ≤ c.1.val+1)
      (hy : c.2.val ≤ j.val ∧ j.val ≤ c.2.val+1) : grid v i j = grid w i j := by
    apply same
    intro hp
    have ex := congrArg (fun k : Fin 5 × Fin 5 => k.1.val) hp
    have ey := congrArg (fun k : Fin 5 × Fin 5 => k.2.val) hp
    exact outside ⟨ex ▸ hx.1, ex ▸ hx.2, ey ▸ hy.1, ey ▸ hy.2⟩
  have sw := corner c.1.castSucc c.2.castSucc (by simp) (by simp)
  have se := corner c.1.succ c.2.castSucc (by simp) (by simp)
  have nw := corner c.1.castSucc c.2.succ (by simp) (by simp)
  have ne := corner c.1.succ c.2.succ (by simp) (by simp)
  simp only [faces,curl,curlGrid,sw,se,nw,ne]

private theorem ring_frozen (g s : ℝ) (c : Cell) (h : ¬ Mutable .ring bottomMask lowerLeft c) :
    faces (bottomEdges ![g,0,0,0]) c = faces (bottomEdges ![g,0,0,s]) c := by
  apply frozen_from_grid (2,1) (ring_grid g s)
  rw [ring_mutable_coarsen] at h
  intro inside
  norm_num at inside
  exact h (by omega)

private theorem parent_frozen (g b : ℝ) (c : Cell) (h : ¬ Mutable .parent leftChildMask lowerLeft c) :
    faces (bottomEdges ![g,0,0,0]) c = faces (bottomEdges ![g,b,0,0]) c := by
  apply frozen_from_grid (1,1) (parent_grid g b)
  rw [parent_mutable] at h
  intro inside
  norm_num at inside
  exact h (by omega)

/-- The frozen distant fine cell fixes the coarse hat and the right bubble.
Constancy of the two BL east half-faces and the BL interior vertical midline
then fixes the remaining two nodal freedoms. -/
private theorem pinned_coarsening (g b s : ℝ) (q : Edges) (hdata : retained q = 0)
    (hbottom : Fits .bottom q) (hleft : FitsParent q 0 0)
    (hfrozen : faces q (3,1) = faces (bottomEdges ![g,b,0,s]) (3,1)) :
    q = bottomEdges ![g,0,0,0] := by
  obtain ⟨v,rfl⟩ := (exact_fiber .bottom q).mp ⟨hdata,hbottom⟩
  have north := congrArg Faces.north hfrozen
  have south := congrArg Faces.south hfrozen
  change -2*(0-v 0/2) = -2*(0-g/2) at north
  change -2*(0-(v 0/4+v 2)) = -2*(0-(g/4+0)) at south
  obtain ⟨f,hf⟩ := hleft
  have west := (congrArg Faces.east (hf 0 0)).trans (congrArg Faces.east (hf 0 1)).symm
  have east := (congrArg Faces.east (hf 1 0)).trans (congrArg Faces.east (hf 1 1)).symm
  change 2*(v 0/4+v 1-0) = 2*(v 0/2-(v 0/4+v 1)) at west
  change 2*(v 0/2+v 3-0) = 2*(v 0-(v 0/2+v 3)) at east
  have hv : v = ![g,0,0,0] := by
    funext i
    fin_cases i
    · exact (show v 0 = g by linarith only [north])
    · exact (show v 1 = 0 by linarith only [west])
    · exact (show v 2 = 0 by linarith only [north,south])
    · exact (show v 3 = 0 by linarith only [east])
  rw [bottomEdges,hv]

/-- The full local-ring constrained target fiber is a singleton on coarsening. -/
theorem ring_feasible_iff (g s : ℝ) (q : Edges) :
    Feasible .ring bottomMask rightChildMask lowerLeft (bottomEdges ![g,0,0,s]) q ↔
      q = bottomEdges ![g,0,0,0] := by
  constructor
  · intro h
    have hdata : retained q = 0 := h.data.trans (curl_retained _)
    have hfit : Fits .bottom q := fun i => h.conforms (i,1) (by fin_cases i <;> rfl)
    have hleft := h.conforms lowerLeft (by rfl)
    have freeze := h.frozen (3,1) (by decide +kernel)
    exact pinned_coarsening g 0 s q hdata hfit hleft freeze
  · rintro rfl
    exact ⟨(curl_retained _).trans (curl_retained _).symm, right_child_conforms g, ring_frozen g s⟩

/-- The parent-only zero-trace bubble also leaves a singleton coarsening fiber. -/
theorem parent_feasible_iff (g b : ℝ) (q : Edges) :
    Feasible .parent leftChildMask coarseMask lowerLeft (bottomEdges ![g,b,0,0]) q ↔
      q = bottomEdges ![g,0,0,0] := by
  constructor
  · intro h
    have hdata : retained q = 0 := h.data.trans (curl_retained _)
    have hfit : Fits .bottom q := fun i => h.conforms (i,1) rfl
    exact pinned_coarsening g b 0 q hdata hfit (h.conforms lowerLeft rfl)
      (h.frozen (3,1) (by decide +kernel))
  · rintro rfl
    exact ⟨(curl_retained _).trans (curl_retained _).symm, coarse_conforms g, parent_frozen g b⟩

private theorem leastChange_singleton {mode before after r old out}
    (h : ∀ q, Feasible mode before after r old q ↔ q = out) (q : Edges) :
    LeastChange mode before after r old q ↔ q = out := by
  constructor
  · exact fun hq => (h q).mp hq.1
  · rintro rfl
    refine ⟨(h _).mpr rfl, ?_⟩
    intro v hv
    rw [(h v).mp hv]

private theorem leastChange_identity {mode before after r old} (h : Conforms after old) (q : Edges) :
    LeastChange mode before after r old q ↔ q = old := by
  have feasible : Feasible mode before after r old old := ⟨rfl,h,fun _ _ => rfl⟩
  constructor
  · intro hq
    have hl : ‖realize q - realize old‖ ^ 2 ≤ 0 := by simpa using hq.2 old feasible
    have hn := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hl (sq_nonneg _))
    exact realize_injective (sub_eq_zero.mp (norm_eq_zero.mp hn))
  · rintro rfl
    refine ⟨feasible, ?_⟩
    intro v _
    simp

theorem ring_closed (g s : ℝ) :
    ClosedRun .ring bottomMask rightChildMask lowerLeft (bottomEdges ![g,0,0,s])
      (bottomEdges ![g,0,0,0]) (bottomEdges ![g,0,0,0]) := by
  refine ⟨⟨by decide +kernel,rfl⟩,⟨by decide +kernel,rfl⟩,bottom_conforms _,?_,?_⟩
  · exact leastChange_singleton (ring_feasible_iff g s)
  · exact leastChange_identity (bottom_conforms _)

theorem parent_closed (g b : ℝ) :
    ClosedRun .parent leftChildMask coarseMask lowerLeft (bottomEdges ![g,b,0,0])
      (bottomEdges ![g,0,0,0]) (bottomEdges ![g,0,0,0]) := by
  refine ⟨⟨by decide +kernel,rfl⟩,⟨by decide +kernel,rfl⟩,left_child_conforms g b,?_,?_⟩
  · exact leastChange_singleton (parent_feasible_iff g b)
  · exact leastChange_identity (left_child_conforms g 0)

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.LocalControls
