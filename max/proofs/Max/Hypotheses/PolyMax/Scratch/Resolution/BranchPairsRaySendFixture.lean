import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendReplay
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCage

/-! # Retaining the actual barriers and the exact array

Fix the angular scale, all sender deadlines and extra preparation
before constructing the strip array. The same compact angular
region will test arrivals from roots outside the named list.
Each transfer has its own compact cylinder within the packet ball.
The common inner list lies inside every one of those cylinders.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendFixture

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

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {s ε η R h δ τ : ℝ} {i j : Fin (N m)} {x : Space}

abbrev Table (a : Data (N m)) (z : Fin (2*m) → Space) (s R h δ : ℝ) :=
  Basin a z (bill (N m) s (linear (N m))) R h δ

abbrev size (n : ℕ) := width (debit n)

structure Fixture (a : Data (N m)) (z : Fin (2*m) → Space) (s ε η R h δ : ℝ)
    (b : Table a z s R h δ) : Prop where
  large : 128 ≤ N m
  sp : 0 < s
  rp : 0 < R
  hp : 0 < h
  dp : 0 < δ
  proof : Receipt a z s ε η (linear (N m)) (debit (N m)) (bits (N m)) (bits (N m)) R h δ b
  data : ∃ e, Replay (Fit e s (linear (N m)) (bits (N m)) (bits (N m)) (size (N m))) a
    (bill (N m) s (linear (N m))) R h δ
  band : ClosedBand a h (size (N m))
  stay : Stays a z h (size (N m))
  enclosed : Enclosed a h η R

theorem actual (m : ℕ) (hn : 128 ≤ N m) (ep : 0 < ε) (hp : 0 < η)
    {H : Data (N m) → Prop} (freq : Frequent H) :
    ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (s R h δ : ℝ) (b : Table a z s R h δ),
      H a ∧ Fixture a z s ε η R h δ b := by
  have mp : 0 < m := by unfold N at hn; omega
  obtain ⟨e,big⟩ := pow_unbounded_of_one_lt (250/ε) (by norm_num : (1:ℝ) < 2)
  have hi := ((div_lt_iff₀ ep).mp big).le
  obtain ⟨s,sp,_,pick⟩ := BranchPairsRaySendChoose.enclosed m e mp
  let n := N m
  obtain ⟨gp,gs⟩ := BranchPairsRayWeakReplay.size (debit n)
  obtain ⟨a,z,R,h,δ,rp,pos,dp,aux,fit,b,stay,fall,band⟩ := pick (linear n)
    (bits n) (bits n) (bill n s (linear n)) _ _ gp gs hp H freq
  have r := receipt mp sp pos hi (height hn).ge fit b stay fall.all
  exact ⟨a,z,s,R,h,δ,b,aux,hn,sp,rp,pos,dp,r,⟨e,fit⟩,band,stay,fall⟩

def names (h : ℝ) (z : Fin (2*m) → Space) := (rowset h z).image z

variable {b : Table a z s R h δ}

theorem mem (hx : x ∈ names h z) : Inner m h x := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp hi).2

theorem sub (b : Table a z s R h δ) : names h z ⊆ rows b.sample :=
  Finset.image_mono z (Finset.subset_univ _)

theorem many (f : Fixture a z s ε η R h δ b) : 2*m-5 ≤ (names h z).card := by
  obtain ⟨_,fit⟩ := f.data
  rw [names,Finset.card_image_of_injective _ b.sample.inj]
  exact BranchPairsRaySendRows.count f.hp fit.1.1 b

theorem packet (f : Fixture a z s ε η R h δ b) (hi : i ∈ donors j) :
    ∃ K t, Cage a i j R h η t K ∧
      (↑(names h z) : Set Space) ⊆ K ∩ {x | Equilibrium a.1 a.2 x} ∧
      K ∩ {x | Equilibrium a.1 a.2 x} ⊆ BranchCircleCone.roots a 0 R := by
  obtain ⟨K,t,c⟩ := cage f.enclosed f.proof.regular hi
  refine ⟨K,t,c,fun x hx => ⟨c.covers x (mem hx),(regular b.sample x (sub b hx)).1⟩,?_⟩
  intro x hx
  exact ⟨by rw [dist_comm]; exact c.inside hx.1,hx.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendFixture
