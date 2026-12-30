import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakLevel
import Max.Hypotheses.PolyMax.Diagonal.JointWeakUse
import Max.Hypotheses.PolyMax.Diagonal.JointWeakDebit

/-! # Both entry accounts on one realized strip

For an arbitrary supplied initial tolerance ε all named starts can
fail. In this case one cannot discard the start cost and bill later
entries instead. At the common positive floor τ, every named start
passes and not a single direction inside the strip incurs an entry.
The certificate uses one menu even for all singular limits.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakFlows

open Electrostatics BranchPairsData BranchCircleInverse BranchPairsRayWeakRoom
open BranchPairsRayWeakStrip BranchPairsRayBasin BranchPairsRayRoute BranchPairsRayArea
open BranchPairsRayWeakFloor BranchPairsRayWeakUpper
open PolyMax.Diagonal RayTrace RayAngle RayIntegral RaySurface
open PolyMax.Diagonal JointWeak JointWeakFloor JointWeakUse JointWeakDebit
open MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {m e d : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {x : Space}
  {s R h δ τ ε B : ℝ} {M : Menu (N m)}

abbrev rows (z : Fin (2*m) → Space) := Finset.univ.image z

theorem initial (hp : 0 < h) (size : 250 ≤ 2^e * ε) (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ) (floor : Floor a.1 a.2 τ) :
    (rows z).card = 2*m ∧ starts a.1 a.2 ε d (rows z) = ∅ ∧
      starts a.1 a.2 τ d (rows z) = rows z := by
  have inside (j) := BranchPairsRayCell.starts test.1.1 hp (b.marked j)
  refine ⟨by rw [rows,Finset.card_image_of_injective _ b.sample.inj,
    Finset.card_univ,Fintype.card_fin],?_,?_⟩
  · apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨f,fit⟩ := RayRationalFrame.select (p := a.1) (x := z j) (b.low _ (inside j)).off
    have zero : field a.1 a.2 (z j) = 0 := (b.marked j).2.2
    exact out ⟨f,dim (test.2 _ (inside j)).1 size fit (by rw [zero]; exact le_rfl) d⟩
  · apply Finset.filter_true_of_mem
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact BranchPairsRayWeakFloor.clear sp test (inside j) floor

theorem large (test : Replay (layout e s) a B R h δ) (size : 250 ≤ 2^e * ε)
    (b : Basin a z B R h δ) (j : Fin (2*m)) (c : Space)
    (cp : 0 < c 0) (view : angle c ∈ strip) (u : unitInterval) (y : Space)
    (hit : (u,y) ∈ closure (route a.1 a.2 (z j) c)) (d : ℕ) :
    y ∈ weak a.1 a.2 ε d := by
  obtain ⟨off,eq⟩ := JointWeakPath.values test.1.1.regular.1.inj
    test.1.1.regular.1.active hit
  obtain ⟨f,fit⟩ := RayRationalFrame.select off
  have nn : 0 ≤ field a.1 a.2 y 0 := by
    rw [eq,PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg u.property.1 cp.le
  exact ⟨f,dim (test.2 _ (b.lift j c cp view u y hit).1).1 size fit nn d⟩

theorem none (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ) (floor : Floor a.1 a.2 τ)
    (j : Fin (2*m)) : JointWeakEntry.exposed a.1 a.2 τ d (z j) ∩ strip = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨⟨_,c,cp,rfl,u,y,hit,loss⟩,view⟩
  exact BranchPairsRayWeakFloor.clear sp test
    (b.lift j c cp view u y (subset_closure hit)).1 floor loss

theorem path (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ) (floor : Floor a.1 a.2 τ)
    (models : Valid a.1 a.2 d M) {v : Plane} (inside : v ∈ strip) (j : Fin (2*m)) :
    Protected a.1 a.2 τ d M v (z j) := by
  have out : v ∉ JointWeakEntry.exposed a.1 a.2 τ d (z j) := by
    intro miss
    have mem : v ∈ JointWeakEntry.exposed a.1 a.2 τ d (z j) ∩ strip := ⟨miss,inside⟩
    rw [none sp test b floor] at mem
    exact mem
  exact protect test.1.1.regular.1.inj test.1.1.regular.1.active floor.pos models
    ⟨inside.1,by linarith [inside.2.1],inside.2.2⟩ out

theorem sums (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ) (floor : Floor a.1 a.2 τ) :
    (∑ j, volume (JointWeakEntry.exposed a.1 a.2 τ d (z j) ∩ strip)) = 0 ∧
      omitted a.1 a.2 τ d (rows z) ∩ strip = ∅ := by
  refine ⟨by simp only [none sp test b floor,measure_empty,Finset.sum_const_zero],?_⟩
  apply eq_empty_of_forall_notMem
  rintro v ⟨hex,inside⟩
  obtain ⟨y,hy,miss⟩ := mem_iUnion₂.mp hex
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  have mem : v ∈ JointWeakEntry.exposed a.1 a.2 τ d (z j) ∩ strip := ⟨miss,inside⟩
  rw [none sp test b floor] at mem
  exact mem

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakFlows
