import Mhd.Bridges.RankOneKypMomentCoverBridge

/-! Preorder traversal with the extracted roots and bisections. -/

namespace Mhd.RankOneKypMomentCover.Traversal

open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel

def sameCell (c d : Cell) : Bool :=
  decide (c.rho.lo = d.rho.lo ∧ c.rho.hi = d.rho.hi ∧ c.t.lo = d.t.lo ∧ c.t.hi = d.t.hi)

theorem eq_of_sameCell {c d : Cell} (h : sameCell c d = true) : c = d := by
  simp only [sameCell, decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  rw [show c = ⟨⟨c.rho.lo,c.rho.hi⟩,⟨c.t.lo,c.t.hi⟩⟩ from rfl, h₁, h₂, h₃, h₄]

/-- Instructions carry a split axis or a leaf witness. A witness cannot
choose the cell on which it will be checked. -/
inductive Node (W : Type) where
  | split (axis : Axis)
  | leaf (witness : W)

variable {W : Type}

/-- The head of the stack is the next cell. A split visits the lower child
first. Missing and trailing instructions both fail. -/
private def walk (accept : Cell → W → Bool) : List (Node W) → List Cell → Bool
  | [], pending => pending.isEmpty
  | _ :: _, [] => false
  | .leaf w :: ns, c :: cs => accept c w && walk accept ns cs
  | .split axis :: ns, c :: cs =>
    match bisect c axis with
    | ok (some (l, r)) => walk accept ns (l :: r :: cs)
    | _ => false

/-- Replay a complete region with the same 1023-node limit as the Rust checker. -/
def check (accept : Cell → W → Bool) (region : Region) (nodes : List (Node W)) : Bool :=
  decide (nodes.length ≤ 1023) &&
    match root region with
    | ok c => walk accept nodes [c]
    | _ => false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {accept : Cell → W → Bool} {nodes : List (Node W)} {region : Region}

private theorem walk_sound (leaf : ∀ c w, accept c w = true → Excludes E c)
    {pending : List Cell} (h : walk accept nodes pending = true) :
    ∀ c ∈ pending, Excludes E c := by
  induction nodes generalizing pending with
  | nil =>
    cases pending <;> simp [walk] at *
  | cons node ns ih =>
    cases pending with
    | nil => simp
    | cons c cs =>
      cases node with
      | leaf w =>
        rw [walk, Bool.and_eq_true] at h
        exact List.forall_mem_cons.mpr ⟨leaf c w h.1, ih h.2⟩
      | split axis =>
        rw [walk] at h
        split at h
        · rename_i l r hs
          obtain ⟨hl, rest⟩ := List.forall_mem_cons.mp (ih h)
          obtain ⟨hr, ht⟩ := List.forall_mem_cons.mp rest
          exact List.forall_mem_cons.mpr ⟨Excludes.join hs hl hr, ht⟩
        · cases h

/-- An accepted stream proves exclusion over the entire fixed closed root. -/
theorem sound (leaf : ∀ c w, accept c w = true → Excludes E c)
    (h : check accept region nodes = true) : Covered E region := by
  rw [check, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · rename_i c hr
    exact ⟨c, hr, walk_sound leaf h c (by simp)⟩
  · cases h

/-- The 13 split instructions and 14 leaf positions of the Pilot section of
`tests/fixtures/rank_one_moment_cover.txt`. Unit payloads exercise the shape alone. -/
def pilotShape : List (Node Unit) :=
  [.split .Speed,
    .split .Transverse,
      .split .Transverse,
        .split .Transverse, .leaf (), .leaf (),
        .split .Transverse, .leaf (), .leaf (),
      .split .Transverse,
        .split .Transverse, .leaf (), .split .Speed, .leaf (), .leaf (),
        .leaf (),
    .split .Transverse,
      .split .Transverse, .leaf (), .split .Transverse, .leaf (), .leaf (),
      .split .Transverse, .leaf (), .split .Transverse, .leaf (), .leaf ()]

theorem pilot_shape : check (fun _ _ => true) .Pilot pilotShape = true := by decide +kernel

example : check (fun _ _ => true) .Pilot pilotShape.dropLast = false := by decide +kernel

example : check (fun _ _ => true) .Pilot (pilotShape ++ [.leaf ()]) = false := by decide +kernel

example : check (fun _ _ => true) .Slice [.split .Speed, .leaf (), .leaf ()] = false := by
  decide +kernel

-- The Pilot speed midpoint is 194496. Require each child in its proper position.
example : check (fun c lo => c.rho.lo.val == lo) .Pilot
    [.split .Speed, .leaf 193152, .leaf 194496] = true := by decide +kernel

example : check (fun c lo => c.rho.lo.val == lo) .Pilot
    [.split .Speed, .leaf 194496, .leaf 193152] = false := by decide +kernel

end Mhd.RankOneKypMomentCover.Traversal
