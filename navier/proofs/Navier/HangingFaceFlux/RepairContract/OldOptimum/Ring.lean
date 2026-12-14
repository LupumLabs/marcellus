import Navier.HangingFaceFlux.RepairContract.OldOptimum.Patch

/-! One-ring RT₀ coarsening. Each side uses a normal coordinate increasing out of P
and a tangential coordinate increasing with the global tangential coordinate. -/

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum

open PhysicalRT0
open FrozenTrace (Square)
open TargetGap (lo)

noncomputable section

inductive Side | west | east | south | north
  deriving DecidableEq, Fintype

/-- Outward normal value of the parent (also the neighbor's positive normal coordinate). -/
def Side.normal (s : Side) (b : Faces) : ℝ := match s with
  | .west => -b.west | .east => b.east | .south => -b.south | .north => b.north

def Side.halfNormal (s : Side) (d : Data) : Fin 2 → ℝ := match s with
  | .west => fun j => -d.west j | .east => d.east
  | .south => fun i => -d.south i | .north => d.north

theorem Side.normal_data (s : Side) (b : Faces) (f : ℝ) (j : Fin 2) :
    s.halfNormal (b.data f) j = s.normal b := by cases s <;> rfl

theorem Side.normal_mean (s : Side) (d : Data) :
    s.normal (averagedFaces d) = halfMean (s.halfNormal d) := by
  cases s <;> dsimp [Side.normal, Side.halfNormal, averagedFaces, halfMean] <;> ring

/-- The actual half-size neighbor squares, in positive global x,y coordinates. -/
def Side.square (s : Side) (i : Fin 2) : Square := match s with
  | .west => ⟨-1/2,lo i,1/2,by norm_num⟩ | .east => ⟨1,lo i,1/2,by norm_num⟩
  | .south => ⟨lo i,-1/2,1/2,by norm_num⟩ | .north => ⟨lo i,1,1/2,by norm_num⟩

theorem distinct_sides_no_edge {s t : Side} (hst : s ≠ t) (i j : Fin 2) :
    ¬ (s.square i).verticalFace (t.square j) ∧ ¬ (s.square i).horizontalFace (t.square j) := by
  cases s <;> cases t <;> first | contradiction | (fin_cases i <;> fin_cases j <;>
    norm_num [Side.square, lo, Square.verticalFace, Square.horizontalFace, Square.right, Square.top,
      max_def, min_def])

/-- Face constants in the oriented normal and tangential coordinates on a neighboring cell
are (inner, outer, tangent-low, tangent-high). This signed permutation expresses them in x,y. -/
def Side.globalFaces (s : Side) (b : Faces) : Faces := match s with
  | .west => ⟨-b.east,-b.west,b.south,b.north⟩
  | .east => b
  | .south => ⟨b.south,b.north,-b.east,-b.west⟩
  | .north => ⟨b.south,b.north,b.west,b.east⟩

def Faces.net (b : Faces) : ℝ := b.east-b.west + (b.north-b.south)

theorem Side.net_global (s : Side) (b : Faces) : (s.globalFaces b).net = b.net := by
  cases s <;> dsimp [Side.globalFaces,Faces.net] <;> ring

/-- The RT₀ polynomial specified by four coordinate-normal values on a physical square. -/
def Faces.onSquare (b : Faces) (K : Square) (z : ℂ) : ℂ :=
  b.parent.eval ⟨(z.re-K.left)/K.side,(z.im-K.bottom)/K.side⟩

theorem Faces.onSquare_faces (b : Faces) (K : Square) (r : ℝ) :
    (b.onSquare K ⟨K.left,r⟩).re = b.west ∧
    (b.onSquare K ⟨K.right,r⟩).re = b.east ∧
    (b.onSquare K ⟨r,K.bottom⟩).im = b.south ∧
    (b.onSquare K ⟨r,K.top⟩).im = b.north := by
  simp [Faces.onSquare, Faces.parent, ParentRT0.eval, Square.right, Square.top, K.side_pos.ne']

theorem Faces.onSquare_divergence (b : Faces) (K : Square) (z : ℂ) :
    planarDivergence (b.onSquare K) z = b.net/K.side := by
  have dx := (((Complex.reCLM.hasFDerivAt (x := z)).sub_const K.left).mul_const K.side⁻¹).const_mul
    (b.east-b.west)
  have dy := (((Complex.imCLM.hasFDerivAt (x := z)).sub_const K.bottom).mul_const K.side⁻¹).const_mul
    (b.north-b.south)
  have d := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((dx.const_add b.west).prodMk (dy.const_add b.south))
  change HasFDerivAt (b.onSquare K) _ z at d
  simp [planarDivergence,d.fderiv,Faces.net,smul_apply,div_eq_mul_inv]
  ring

@[ext] structure NeighborPair where
  lower : Faces
  upper : Faces

namespace NeighborPair

def shared (p : NeighborPair) : Prop := p.lower.north = p.upper.south

def mean (p : NeighborPair) : ℝ := (p.lower.west+p.upper.west)/2
def delta (p : NeighborPair) : ℝ := p.mean-p.lower.west

/-- The lower neighbor gains δ on its inner face and the upper loses δ. The common
tangential face gains δ in both cells' coordinate-normal convention. -/
def project (p : NeighborPair) : NeighborPair :=
  ⟨{p.lower with west := p.mean, north := p.lower.north+p.delta},
   {p.upper with west := p.mean, south := p.upper.south+p.delta}⟩

theorem total (p : NeighborPair) :
    p.project.lower.west/2 + p.project.upper.west/2 = p.lower.west/2 + p.upper.west/2 := by
  dsimp [project,mean]; ring

theorem preserves_net (p : NeighborPair) :
    p.project.lower.net = p.lower.net ∧ p.project.upper.net = p.upper.net := by
  constructor <;> dsimp [Faces.net,project,delta,mean] <;> ring

theorem preserves_shared {p : NeighborPair} (h : p.shared) : p.project.shared :=
  congrArg (· + p.delta) h

/-- All four outer traces as whole constant functions, hence also on every exterior
atomic subsegment, irrespective of an adjacent cell's length. -/
def outer (p : NeighborPair) : Fin 4 → ℝ → ℝ :=
  ![fun _ => p.lower.east,fun _ => p.upper.east,fun _ => p.lower.south,fun _ => p.upper.north]

theorem preserves_outer (p : NeighborPair) : p.project.outer = p.outer := rfl

theorem outer_subsegment (p : NeighborPair) (i : Fin 4) (a b : ℝ) :
    Set.EqOn (p.project.outer i) (p.outer i) (Set.Icc a b) := fun _ _ => rfl

theorem project_eq_self {p : NeighborPair} (h : p.lower.west = p.upper.west) : p.project = p := by
  have hm : p.mean = p.lower.west := by dsimp [mean]; rw [← h]; ring
  cases p with
  | mk a b =>
    change a.west = b.west at h
    apply NeighborPair.ext <;> apply Faces.ext <;> simp [project,delta,hm]
    exact h

end NeighborPair

abbrev Neighbors (fine : Set Side) := (s : Side) → s ∈ fine → NeighborPair

structure FreshRing (fine : Set Side) where
  patch : Coeff
  data : Data
  neighbors : Neighbors fine

structure OldRing (fine : Set Side) where
  parent : ParentRT0
  neighbors : Neighbors fine

namespace FreshRing

variable {fine : Set Side}

/-- The four internal child traces, half-sources, and half-boundary values are physical
coefficient equations. Only sides with two old fine neighbors release a trace mode. -/
structure Admissible (r : FreshRing fine) (f : ℝ) : Prop where
  patch : Admits r.data r.patch
  source : ∀ c, r.data.source c = f
  whole : ∀ s ∉ fine, s.halfNormal r.data 0 = s.halfNormal r.data 1
  inner : ∀ s (hs : s ∈ fine), (r.neighbors s hs).lower.west = s.halfNormal r.data 0 ∧
    (r.neighbors s hs).upper.west = s.halfNormal r.data 1
  shared : ∀ s (hs : s ∈ fine), (r.neighbors s hs).shared

def coarsen (r : FreshRing fine) {f : ℝ} (_ : r.Admissible f) : OldRing fine :=
  ⟨(averagedFaces r.data).parent,fun s hs => (r.neighbors s hs).project⟩

/-- Simultaneous construction for every subset of the four affected sides. All unchanged
parent boundary halves, every neighbor's divergence, and all outer traces are preserved. -/
theorem coarsen_exact {r : FreshRing fine} {f : ℝ} (h : r.Admissible f) :
    (r.coarsen h).parent.Admitted ((averagedFaces r.data).data f) ∧
    (∀ s ∉ fine, ∀ i, s.normal (parentFaces (r.coarsen h).parent) = s.halfNormal r.data i) ∧
    ∀ s (hs : s ∈ fine),
      let p := r.neighbors s hs
      let t := (r.coarsen h).neighbors s hs
      t.lower.west = s.normal (parentFaces (r.coarsen h).parent) ∧
      t.upper.west = s.normal (parentFaces (r.coarsen h).parent) ∧
      t.shared ∧ t.lower.net = p.lower.net ∧ t.upper.net = p.upper.net ∧ t.outer = p.outer := by
  have hp : parentFaces (r.coarsen h).parent = averagedFaces r.data := parentFaces_parent _
  refine ⟨mean_parent_admits h.patch h.source,?_,?_⟩
  · intro s hs i
    rw [hp,s.normal_mean]
    have hh := h.whole s hs
    fin_cases i <;> dsimp [halfMean] <;> rw [hh] <;> ring
  · intro s hs
    have hi := h.inner s hs
    have hm : (r.neighbors s hs).mean = s.normal (parentFaces (r.coarsen h).parent) := by
      rw [hp,s.normal_mean,NeighborPair.mean,hi.1,hi.2,halfMean]
    exact ⟨hm,hm,NeighborPair.preserves_shared (h.shared s hs),
      (r.neighbors s hs).preserves_net.1,(r.neighbors s hs).preserves_net.2,rfl⟩

end FreshRing

namespace OldRing

variable {fine : Set Side}

def restrict (t : OldRing fine) : FreshRing fine :=
  ⟨t.parent.restrict,(parentFaces t.parent).data (t.parent.xSlope+t.parent.ySlope),t.neighbors⟩

/-- Old represented central polynomials and neighboring fields are fixed pointwise. -/
theorem coarsen_restrict (t : OldRing fine) {f : ℝ} (h : t.restrict.Admissible f) :
    t.restrict.coarsen h = t := by
  have same (s : Side) (hs : s ∈ fine) :
      (t.neighbors s hs).lower.west = (t.neighbors s hs).upper.west := by
    have hi := h.inner s hs
    simp only [restrict, Side.normal_data] at hi
    exact hi.1.trans hi.2.symm
  cases t with
  | mk p n =>
    simp only [restrict,FreshRing.coarsen,averaged_data,parent_parentFaces]
    congr 1
    funext s hs
    exact NeighborPair.project_eq_self (same s hs)

end OldRing
end
end Navier.HangingFaceFlux.RepairContract.OldOptimum
