import Max.Remeshing.RemeshingWhitneyNoDwellGeometry
import Mathlib.Tactic.DeriveFintype

/-! The oriented edge and face catalogues of the capped Whitney write-halo strip. Coarse and fine
cochains use a single independent coordinate per physical edge, including boundary edges. -/

namespace Max.RemeshingWhitneyWriteHaloStrip

open Matrix

set_option autoImplicit false

inductive Vertex (n : ℕ)
  | line (i : Fin (n+1)) (height : Fin 3)
  | left (top : Bool)
  | right (top : Bool)
  | midpoint
  deriving DecidableEq, Fintype

/-- All edges except the single split base and the three new fine edges. -/
inductive Common (n : ℕ)
  | vertical (i : Fin (n+1)) (top : Bool)
  | horizontal (i : Fin n) (height : Fin 3)
  | diagonal (i : Fin n) (top : Bool)
  | leftSpoke (top : Bool)
  | leftSide (top : Bool)
  | rightSpoke (top : Bool)
  | rightSide (top : Bool)
  | rightBase
  deriving DecidableEq, Fintype

abbrev CoarseEdge (n : ℕ) := Common n ⊕ Unit
abbrev FineEdge (n : ℕ) := Common n ⊕ Fin 3
abbrev Coarse (n : ℕ) := CoarseEdge n → ℝ
abbrev Fine (n : ℕ) := FineEdge n → ℝ

/-- The unchanged triangles. In a column the two booleans select upper/lower and
first/second in the counterclockwise vertex lists of the construction. -/
inductive Ordinary (n : ℕ)
  | left (top : Bool)
  | column (i : Fin n) (top first : Bool)
  | right (top : Bool)
  | tip
  deriving DecidableEq, Fintype

/-- `none` is the sole split parent. -/
abbrev Cell (n : ℕ) := Option (Ordinary n)
abbrev FineCell (n : ℕ) := Ordinary n ⊕ Bool

inductive Shape
  | leftLower | source | leftUpper | lowerOne | lowerTwo | upperOne | upperTwo
  | rightLower | rightMiddle | rightUpper | childTop | childBottom
  deriving DecidableEq, Fintype

variable {n : ℕ}

def shape : Ordinary n → Shape
  | .left false => .leftLower
  | .left true => .leftUpper
  | .column _ false true => .lowerOne
  | .column _ false false => .lowerTwo
  | .column _ true true => .upperOne
  | .column _ true false => .upperTwo
  | .right false => .rightLower
  | .right true => .rightUpper
  | .tip => .rightMiddle

def coarseShape : Cell n → Shape := Option.elim' .source shape
def fineShape : FineCell n → Shape := Sum.elim shape (fun top => if top then .childTop else .childBottom)

abbrev PointQ := RemeshingWhitneyNoDwellGeometry.PointQ

def point : Vertex n → PointQ
  | .line i h => (i.val, (h.val : ℚ) - 1)
  | .left t => (-1, if t then 1/2 else -1/2)
  | .right t => ((n:ℚ)+1, if t then 1/2 else -1/2)
  | .midpoint => (-1,0)

def next : Fin 3 → Fin 3 := ![1,2,0]

def ordinaryVertices : Ordinary n → Fin 3 → Vertex n
  | .left false => ![.line 0 1, .left false, .line 0 0]
  | .left true => ![.line 0 1, .line 0 2, .left true]
  | .column i false true => ![.line i.castSucc 0, .line i.succ 0, .line i.succ 1]
  | .column i false false => ![.line i.castSucc 0, .line i.succ 1, .line i.castSucc 1]
  | .column i true true => ![.line i.castSucc 1, .line i.succ 1, .line i.succ 2]
  | .column i true false => ![.line i.castSucc 1, .line i.succ 2, .line i.castSucc 2]
  | .right false => ![.line (Fin.last n) 1, .line (Fin.last n) 0, .right false]
  | .right true => ![.line (Fin.last n) 1, .right true, .line (Fin.last n) 2]
  | .tip => ![.line (Fin.last n) 1, .right false, .right true]

def coarseVertices : Cell n → Fin 3 → Vertex n
  | some c => ordinaryVertices c
  | none => ![.line 0 1, .left true, .left false]

def fineVertices : FineCell n → Fin 3 → Vertex n
  | .inl c => ordinaryVertices c
  | .inr true => ![.line 0 1, .left true, .midpoint]
  | .inr false => ![.line 0 1, .midpoint, .left false]

def commonEnds : Common n → Vertex n × Vertex n
  | .vertical i false => (.line i 0, .line i 1)
  | .vertical i true => (.line i 1, .line i 2)
  | .horizontal i h => (.line i.castSucc h, .line i.succ h)
  | .diagonal i false => (.line i.castSucc 0, .line i.succ 1)
  | .diagonal i true => (.line i.castSucc 1, .line i.succ 2)
  | .leftSpoke t => (.line 0 1, .left t)
  | .leftSide t => (.line 0 (if t then 2 else 0), .left t)
  | .rightSpoke t => (.line (Fin.last n) 1, .right t)
  | .rightSide t => (.line (Fin.last n) (if t then 2 else 0), .right t)
  | .rightBase => (.right false, .right true)

def coarseEnds : CoarseEdge n → Vertex n × Vertex n :=
  Sum.elim commonEnds (fun _ => (.left false, .left true))

def fineEnds : FineEdge n → Vertex n × Vertex n :=
  Sum.elim commonEnds ![(.line 0 1, .midpoint), (.left true,.midpoint), (.left false,.midpoint)]

/-- The Boolean is true exactly when stored edge orientation agrees with the cyclic face edge. -/
def ordinaryIncidence : Ordinary n → Fin 3 → Common n × Bool
  | .left false => ![(.leftSpoke false,true), (.leftSide false,false), (.vertical 0 false,true)]
  | .left true => ![(.vertical 0 true,true), (.leftSide true,true), (.leftSpoke true,false)]
  | .column i false true => ![(.horizontal i 0,true), (.vertical i.succ false,true), (.diagonal i false,false)]
  | .column i false false => ![(.diagonal i false,true), (.horizontal i 1,false), (.vertical i.castSucc false,false)]
  | .column i true true => ![(.horizontal i 1,true), (.vertical i.succ true,true), (.diagonal i true,false)]
  | .column i true false => ![(.diagonal i true,true), (.horizontal i 2,false), (.vertical i.castSucc true,false)]
  | .right false => ![(.vertical (Fin.last n) false,false), (.rightSide false,true), (.rightSpoke false,false)]
  | .right true => ![(.rightSpoke true,true), (.rightSide true,false), (.vertical (Fin.last n) true,false)]
  | .tip => ![(.rightSpoke false,true), (.rightBase,true), (.rightSpoke true,false)]

def coarseIncidence : Cell n → Fin 3 → CoarseEdge n × Bool
  | some c => fun k => Prod.map Sum.inl id (ordinaryIncidence c k)
  | none => ![(.inl (.leftSpoke true),true), (.inr (),false), (.inl (.leftSpoke false),false)]

def fineIncidence : FineCell n → Fin 3 → FineEdge n × Bool
  | .inl c => fun k => Prod.map Sum.inl id (ordinaryIncidence c k)
  | .inr true => ![(.inl (.leftSpoke true),true), (.inr 1,true), (.inr 0,false)]
  | .inr false => ![(.inr 0,true), (.inr 2,false), (.inl (.leftSpoke false),false)]

def orient {V : Type*} (ab : V × V) (forward : Bool) : V × V :=
  if forward then ab else ab.swap

private theorem ordinary_endpoints (c : Ordinary n) (k : Fin 3) :
    orient (commonEnds (ordinaryIncidence c k).1) (ordinaryIncidence c k).2 =
      (ordinaryVertices c k, ordinaryVertices c (next k)) := by
  cases c with
  | left b | right b => cases b <;> fin_cases k <;> rfl
  | column i b f => cases b <;> cases f <;> fin_cases k <;> rfl
  | tip => fin_cases k <;> rfl

theorem coarse_endpoints (c : Cell n) (k : Fin 3) :
    orient (coarseEnds (coarseIncidence c k).1) (coarseIncidence c k).2 =
      (coarseVertices c k, coarseVertices c (next k)) := by
  cases c with
  | none => fin_cases k <;> rfl
  | some c => exact ordinary_endpoints c k

theorem fine_endpoints (c : FineCell n) (k : Fin 3) :
    orient (fineEnds (fineIncidence c k).1) (fineIncidence c k).2 =
      (fineVertices c k, fineVertices c (next k)) := by
  cases c with
  | inl c => exact ordinary_endpoints c k
  | inr b => cases b <;> fin_cases k <;> rfl

/-- Cartesian templates up to horizontal translation, with their counterclockwise local order. -/
def corners : Shape → Fin 3 → PointQ
  | .leftLower => ![(0,0),(-1,-1/2),(0,-1)]
  | .source => ![(0,0),(-1,1/2),(-1,-1/2)]
  | .leftUpper => ![(0,0),(0,1),(-1,1/2)]
  | .lowerOne => ![(0,-1),(1,-1),(1,0)]
  | .lowerTwo => ![(0,-1),(1,0),(0,0)]
  | .upperOne => ![(0,0),(1,0),(1,1)]
  | .upperTwo => ![(0,0),(1,1),(0,1)]
  | .rightLower => ![(0,0),(0,-1),(1,-1/2)]
  | .rightMiddle => ![(0,0),(1,-1/2),(1,1/2)]
  | .rightUpper => ![(0,0),(1,1/2),(0,1)]
  | .childTop => ![(0,0),(-1,1/2),(-1,0)]
  | .childBottom => ![(0,0),(-1,0),(-1,-1/2)]

def offset : Ordinary n → ℚ
  | .left _ => 0
  | .column i _ _ => i.val
  | .right _ | .tip => n

private theorem ordinary_corners (c : Ordinary n) (k : Fin 3) :
    point (ordinaryVertices c k) = (offset c, 0) + corners (shape c) k := by
  cases c with
  | left b | right b => cases b <;> fin_cases k <;> ext <;> norm_num [point, ordinaryVertices,
      offset, corners, shape, Matrix.cons_val_two]
  | column i b f => cases b <;> cases f <;> fin_cases k <;> ext <;> norm_num [point, ordinaryVertices,
      offset, corners, shape, Matrix.cons_val_two, Fin.val_succ]
  | tip => fin_cases k <;> ext <;> norm_num [point, ordinaryVertices, offset, corners, shape, Matrix.cons_val_two]

theorem coarse_corners (c : Cell n) (k : Fin 3) :
    point (coarseVertices c k) = (c.elim 0 offset,0) + corners (coarseShape c) k := by
  cases c with
  | some c => exact ordinary_corners c k
  | none => fin_cases k <;> ext <;> norm_num [point, coarseVertices, corners, coarseShape, Matrix.cons_val_two]

theorem fine_corners (c : FineCell n) (k : Fin 3) :
    point (fineVertices c k) = (c.elim offset (fun _ => 0),0) + corners (fineShape c) k := by
  cases c with
  | inl c => exact ordinary_corners c k
  | inr b => cases b <;> fin_cases k <;> ext <;> norm_num [point, fineVertices, corners, fineShape, Matrix.cons_val_two]

/-- The source split has one new vertex, halfway along its oriented boundary base. -/
theorem midpoint_on_base (n : ℕ) :
    point (Vertex.midpoint (n := n)) =
      (1/2 : ℚ) • (point (Vertex.left (n := n) false) + point (Vertex.left (n := n) true)) := by
  ext <;> norm_num [point]

noncomputable section

def signed {E : Type*} (x : E → ℝ) (d : E × Bool) : ℝ := if d.2 then x d.1 else -x d.1

def coarseLocal (x : Coarse n) (c : Cell n) (k : Fin 3) : ℝ := signed x (coarseIncidence c k)
def fineLocal (x : Fine n) (c : FineCell n) (k : Fin 3) : ℝ := signed x (fineIncidence c k)

def curl (x : Coarse n) (c : Cell n) : ℝ := ∑ k, coarseLocal x c k
def fineCurl (x : Fine n) (c : FineCell n) : ℝ := ∑ k, fineLocal x c k

def gradient (u : Vertex n → ℝ) (e : CoarseEdge n) : ℝ := u (coarseEnds e).2 - u (coarseEnds e).1

theorem local_gradient (u : Vertex n → ℝ) (c : Cell n) (k : Fin 3) :
    coarseLocal (gradient u) c k = u (coarseVertices c (next k)) - u (coarseVertices c k) := by
  have h := coarse_endpoints c k
  have h' := congrArg (fun e : Vertex n × Vertex n => u e.2 - u e.1) h
  change _ = u (coarseVertices c (next k)) - u (coarseVertices c k) at h'
  rw [← h']
  unfold coarseLocal signed gradient orient
  split <;> simp_all

theorem curl_gradient (u : Vertex n → ℝ) (c : Cell n) : curl (gradient u) c = 0 := by
  simp only [curl, local_gradient, Fin.sum_univ_three]
  change (u (coarseVertices c 1) - u (coarseVertices c 0)) +
    (u (coarseVertices c 2) - u (coarseVertices c 1)) +
    (u (coarseVertices c 0) - u (coarseVertices c 2)) = 0
  ring

def amplitude (i : ℕ) : ℝ := -(1/4) * (-(1/2)) ^ i

@[simp] theorem amplitude_zero : amplitude 0 = -(1/4) := by norm_num [amplitude]
theorem amplitude_succ (i : ℕ) : amplitude (i+1) = -(1/2) * amplitude i := by
  simp [amplitude, pow_succ]
  ring

def potential : Vertex n → ℝ
  | .line i h => if h = 1 then 0 else amplitude i.val
  | .left _ => -2 * amplitude 0
  | .right _ => -(1/2) * amplitude n
  | .midpoint => -2 * amplitude 0

def p (n : ℕ) : Coarse n := gradient potential

theorem curl_p (c : Cell n) : curl (p n) c = 0 := curl_gradient _ _

abbrev far (n : ℕ) : Common n := .rightSpoke false

theorem p_far (n : ℕ) : p n (.inl (far n)) = (1/8) * (-(1/2)) ^ n := by
  change -(1/2) * amplitude n - 0 = _
  rw [amplitude]
  ring

theorem p_far_ne (n : ℕ) : p n (.inl (far n)) ≠ 0 := by
  rw [p_far]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

end

end Max.RemeshingWhitneyWriteHaloStrip
