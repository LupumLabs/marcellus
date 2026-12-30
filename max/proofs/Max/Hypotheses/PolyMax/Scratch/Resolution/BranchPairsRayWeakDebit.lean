import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakStrip
import Max.Hypotheses.PolyMax.SignSpread.DeleteWitness

/-! # The initial debit and the empty entry debit on the strip

Every one of the 2m selected starts is initially weak. The entire
strip of regular paths and all off-site limits are already strictly
inside, so no first boundary equality is possible. Nevertheless at
least m terminal positions are reached on each bearing in the strip.
This is a linear sample. For fixed rate denominator and sufficiently
many labels, every subset of the local packet fails the cardinality
hypothesis of DeleteWitness.Hard. Maximality of the full array and
arrival under a fixed block of charge reversals are not asserted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakDebit

open BranchCircleInverse BranchCircleCone BranchPairsData BranchPairsGeneric
open BranchPairsRayWeak BranchPairsRayWeakStrip BranchPairsRayBasin BranchPairsRayRoute
open Diagonal RaySurface RayTrace RayIntegral RayAngle SignSpread Filter Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {m d : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {B R h δ : ℝ}

/-- Starts in the prescribed local sample at the shared tolerance. -/
def initial (a : Data (N m)) (z : Fin (2*m) → Space) (d : ℕ) :=
  (Finset.univ.image z).filter fun y => Weak d (a,y)

/-- Even one signed row meeting the comparison boundary is allowed as a witness. -/
def Wall (d : ℕ) (a : Data (N m)) (y : Space) :=
  ∃ i H, BranchPairsRaySigned.Fit (a,y) i H ∧ ∃ k < N m, ∃ l j,
    2^d * |row (a,y) i H k l| = price (a,y) j

def entry (a : Data (N m)) (z : Fin (2*m) → Space) (d : ℕ) (u : Plane) :=
  {y | Wall d a y ∧ ∃ j c t, 0 < c 0 ∧ angle c = u ∧
    (t,y) ∈ closure (route a.1 a.2 (z j) c)}

theorem roots_weak (hp : 0 < h) (test : Replay (Quiet d) a B R h δ) :
    ∀ y ∈ roots a 0 R, Weak d (a,y) := fun y hy =>
  (test.2 y (BranchPairsRayCell.starts test.1.1 hp hy)).1

theorem starts (hp : 0 < h) (test : Replay (Quiet d) a B R h δ)
    (b : Basin a z B R h δ) :
    initial a z d = Finset.univ.image z ∧ (initial a z d).card = 2*m := by
  have eq : initial a z d = Finset.univ.image z := by
    apply Finset.filter_true_of_mem
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact roots_weak hp test _ (b.marked j)
  exact ⟨eq,by rw [eq,Finset.card_image_of_injective _ b.sample.inj,
    Finset.card_univ,Fintype.card_fin]⟩

theorem none (test : Replay (Quiet d) a B R h δ) (b : Basin a z B R h δ)
    {u : Plane} (inside : u ∈ strip) : entry a z d u = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro y ⟨⟨i,H,fit,k,hk,l,j,eq⟩,r,c,t,cp,ang,hit⟩
  have hy := (b.lift r c cp (ang ▸ inside) t y hit).1
  exact (test.2 y hy).1 i H fit k hk l j |>.ne eq

theorem debit (m d : ℕ) (mp : 0 < m) (B : ℝ) :
    ∃ (a : Data (N m)) (R h δ : ℝ) (z : Fin (2*m) → Space),
      Replay (Quiet d) a B R h δ ∧ ∃ b : Basin a z B R h δ,
      (initial a z d).card = 2*m ∧ 2*m > (2*m)/8 ∧
      ∀ u ∈ strip, entry a z d u = ∅ ∧
        (m : ℝ≥0∞) ≤ RayPartition.number (BranchPairsRayArea.captured b) (bearing a.1 a.2) u := by
  obtain ⟨a,R,h,δ,_,hp,_,test⟩ := actual m d mp B
  obtain ⟨z,b⟩ := test.1.2
  exact ⟨a,R,h,δ,z,test,b,(starts hp test b).2,by omega,fun u hu =>
    ⟨none test b hu,BranchPairsRayArea.count b hu⟩⟩

/-- Even a proposed maximizing table using every local root is too small. -/
theorem insufficient (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Data (N m)) (R h : ℝ), Packet a R h (1/2) →
      ∀ A : DeleteWitness.Table (N m), (A.T : Set Space) ⊆ roots a 0 R →
        ¬ DeleteWitness.Hard A d := by
  have tend : Tendsto N atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => by change i ≤ N i; unfold N; omega) tendsto_id
  filter_upwards [tend.eventually (Rates.eventual 1 hd)] with m step a R h pkt A sub hard
  have size : (A.T.card : ℕ∞) ≤ ↑(2*m+1) := by
    simpa using (encard_mono sub).trans_eq pkt.exact_count
  have lo := hard.2.2.2.1
  have hi := step.2.2.2
  rw [one_mul] at hi
  have := ENat.coe_le_coe.mp size
  unfold N at *
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakDebit
