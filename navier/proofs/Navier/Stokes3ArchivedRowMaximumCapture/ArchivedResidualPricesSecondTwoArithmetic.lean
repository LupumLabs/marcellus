import Init.Data.Rat.Lemmas

/-! Closed rational grouping uses only the arithmetic fields of the original archive. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.Arithmetic

abbrev Index := Int × Int × Int
abbrev Vec := Rat × Rat × Rat
abbrev Bucket := Index × Vec
abbrev Price := Index × Nat

structure Row where
  index : Index
  wave : Index
  a0 : Vec
  a1 : Vec
  a2 : Vec
  deriving DecidableEq

def amplitude (r : Row) (p : Fin 4) : Vec :=
  if p = 0 then r.a0 else if p = 1 then r.a1 else if p = 2 then r.a2 else (0, 0, 0)

def subIndex (m n : Index) : Index := (m.1 - n.1, m.2.1 - n.2.1, m.2.2 - n.2.2)

def dot (w : Index) (v : Vec) : Rat :=
  (w.1 : Rat) * v.1 + (w.2.1 : Rat) * v.2.1 + (w.2.2 : Rat) * v.2.2

def contribution (left right : Row) (p q : Fin 4) : Vec :=
  let f := dot right.wave (amplitude left p)
  let a := amplitude right q
  (f * a.1, f * a.2.1, f * a.2.2)

def sum : List Vec → Vec
  | [] => (0, 0, 0)
  | a :: tail =>
    let b := sum tail
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def gather (find : Index → Option Row) (rows : List Row) (p q : Fin 4) (m : Index) : Vec :=
  sum (rows.filterMap fun right =>
    (find (subIndex m right.index)).map (fun left => contribution left right p q))

def findByRef (refs : Int → List (Index × Nat)) (rows : List Row) (m : Index) : Option Row :=
  ((refs m.1).find? fun ref => decide (ref.1 = m)).bind (fun ref => rows[ref.2]?)

def readBucket (table : List Bucket) (m : Index) : Vec :=
  ((table.find? fun item => decide (item.1 = m)).map Prod.snd).getD (0, 0, 0)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo.Arithmetic
