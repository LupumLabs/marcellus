import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendFringe

/-! # Opposite signs on the moving physical zero set

Both initial roots in each retained pair lose their regular branches.
Their compact connection also stays off every pole and precedes the
deadline. The connected set can pass through further singularities.
This gives no identification of the two first singular limits.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendLinked

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsGeneric BranchPairsRayBasin
open BranchPairsRayWeakWide BranchPairsRayWeakStrip BranchPairsRaySendZone
open BranchPairsRaySendPath BranchPairsRaySendLoss BranchPairsRaySendCommon
open BranchPairsRaySendShift BranchPairsRaySendRows BranchPairsRayWeakFloor
open Diagonal Level RayIntegral JointTailCensus JointWeakFloor
open scoped ENNReal Classical
open BranchPairsRaySendProduct BranchPairsRaySendWindow BranchPairsRaySendChoose
open BranchPairsRayWeakReplay BranchPairsRayWeakLevel BranchPairsRayWeakRoom
open JointWeakUse JointWeakDebit RaySurface MeasureTheory
open BranchPairsRaySendReceipt JointPolynomialCrowd JointPolynomialPrice
open BranchPairsRaySendBudget
open BranchPairsRaySendOppose BranchPairsRaySendLinear
open RayCount JointTailNamed BranchPairsRaySendCredit
open BranchPairsRaySendRectangle RayAngle RayDirection
open BranchPairsRaySendBearing
open BranchPairsRaySendReplay BranchPairsRaySendGuard Metric Set
open BranchPairsRaySendCage
open BranchPairsRaySendFixture
open BranchPairsRaySendFringe

set_option autoImplicit false
noncomputable section


variable {m n : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {s ε η R h δ t : ℝ} {b : Table a z s R h δ} {K : Set Space}
  {i j : Fin (N m)} {x y : Space}

def Link (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (η : ℝ) (x y : Space) :=
  Equilibrium p q x ∧ Equilibrium p q y ∧
  0 < (fderiv ℝ (field p q) x).det ∧ (fderiv ℝ (field p q) y).det < 0 ∧
  ∃ C ⊆ {w : ℝ × Space | w.1 ∈ Icc (0:ℝ) 1 ∧ w.1 < η ∧ Equilibrium p (mix q i j w.1) w.2},
    IsCompact C ∧ IsConnected C ∧ ((0:ℝ),x) ∈ C ∧ ((0:ℝ),y) ∈ C

def inside (a : Data n) (i j : Fin n) (K : Set Space) (t : ℝ) :=
  {w : ℝ × Space | w.1 ∈ Icc (0:ℝ) t ∧ w.2 ∈ K ∧ field a.1 (mix a.2 i j w.1) w.2 = 0}

theorem physically (c : Cage a i j R h η t K)
    (hx : Equilibrium a.1 a.2 x) (hy : Equilibrium a.1 a.2 y)
    (pos : 0 < (fderiv ℝ (field a.1 a.2) x).det) (neg : (fderiv ℝ (field a.1 a.2) y).det < 0)
    (conn : ∃ C ⊆ inside a i j K t, IsCompact C ∧ IsConnected C ∧
      ((0:ℝ),x) ∈ C ∧ ((0:ℝ),y) ∈ C) : Link a.1 a.2 i j η x y := by
  obtain ⟨C,sub,hc,con,u,v⟩ := conn
  refine ⟨hx,hy,pos,neg,C,?_,hc,con,u,v⟩
  intro w hw
  obtain ⟨ht,hk,zero⟩ := sub hw
  exact ⟨⟨ht.1,ht.2.trans c.short.le⟩,ht.2.trans_lt c.early,
    (c.guard _ ht _ hk).1,zero⟩

theorem loses (c : Cage a i j R h η t K)
    (hx : x ∈ K ∩ {x | Equilibrium a.1 a.2 x}) : Loses a.1 a.2 i j x η :=
  stop c.compact c.guard c.positive c.early.le c.short.le (c.regular x hx.1 hx.2) hx.1

def Matched (v : Sample a.1 a.2 0 z) (η : ℝ) (i j : Fin (N m)) :=
  ∃ u v' : Fin (m-3) → Space, Function.Injective u ∧ Function.Injective v' ∧
    ∀ l, u l ∈ rows v ∧ v' l ∈ rows v ∧ Link a.1 a.2 i j η (u l) (v' l) ∧
      Loses a.1 a.2 i j (u l) η ∧ Loses a.1 a.2 i j (v' l) η

theorem restrict (f : Fixture a z s ε η R h δ b) (c : Cage a i j R h η t K)
    (sub : (↑(names h z) : Set Space) ⊆ K ∩ {x | Equilibrium a.1 a.2 x})
    (ball : K ∩ {x | Equilibrium a.1 a.2 x} ⊆ BranchCircleCone.roots a 0 R)
    {k : ℕ} {u v : Fin k → Space}
    (eq : (K ∩ {x | Equilibrium a.1 a.2 x}).encard = ↑(2*k : ℕ))
    (iu : Function.Injective u) (iv : Function.Injective v)
    (pairs : ∀ l, u l ∈ K ∩ {x | Equilibrium a.1 a.2 x} ∧
      v l ∈ K ∩ {x | Equilibrium a.1 a.2 x} ∧
      0 < (fderiv ℝ (field a.1 a.2) (u l)).det ∧ (fderiv ℝ (field a.1 a.2) (v l)).det < 0 ∧
      ∃ C ⊆ inside a i j K t, IsCompact C ∧ IsConnected C ∧
        ((0:ℝ),u l) ∈ C ∧ ((0:ℝ),v l) ∈ C) :
    Matched b.sample η i j := by
  have ne (a b) : u a ≠ v b := by
    intro h
    have pos := (pairs a).2.2.1
    rw [h] at pos
    exact pos.not_ge (pairs b).2.2.2.1.le
  obtain ⟨e,inj,kept⟩ := trim (one f) iu iv ne
    (fun l => ⟨ball (pairs l).1,ball (pairs l).2.1⟩) (enough f sub eq)
  refine ⟨u ∘ e,v ∘ e,iu.comp inj,iv.comp inj,fun l => ?_⟩
  obtain ⟨hx,hy,pos,neg,conn⟩ := pairs (e l)
  exact ⟨(kept l).1,(kept l).2,physically c hx.2 hy.2 pos neg conn,
    loses c hx,loses c hy⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendLinked
