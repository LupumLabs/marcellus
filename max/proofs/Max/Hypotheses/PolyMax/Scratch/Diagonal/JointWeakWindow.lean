import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakUse
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakRate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRows

/-! # Choosing a bearing inside the actual remaining window

The cost of earlier restrictions is represented by their full union B.
A later set of named starts uses one bearing only when the area left
in Y after B is strictly larger than its personal exclusion budget.
One can keep any additional almost-everywhere condition. At most n
starts need be left without an assigned reached terminal. Every
assigned terminal has a checked model, including singular limits.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakWindow

open Electrostatics RayTrace RayAngle RaySurface RayAtlas RayFoldDirections JointWeak JointWeakFloor
open JointWeakEntry JointWeakLimit JointWeakUse JointWeakDebit JointRows RayIntegral
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {a : Plane} {τ : ℝ} {M : Menu n}
  {U V W : Finset Space} {B Y : Set Plane} {g : Space → Space}

omit [NeZero n] in
theorem available (ok : ∀ x ∈ U, safe p q τ d L x) (sub : V ⊆ U)
    (free : (V.card : ℝ≥0∞) < 2^L * volume (Y \ B))
    {P : Plane → Prop} (ae : ∀ᵐ a ∂volume, P a) :
    ∃ a ∈ Y \ B, a ∉ omitted p q τ d V ∧ P a := by
  by_contra! fail
  have small : volume (Y \ B) ≤ volume (omitted p q τ d V) := by
    apply measure_mono_ae
    filter_upwards [ae] with a good ha
    exact Classical.byContradiction fun miss => fail a ha miss good
  exact free.not_ge ((mul_le_mul_right small _).trans (later ok sub))

theorem terminal (h : Placement p q a W g)
    (use : ∀ x ∈ W, Protected p q τ d M a x) (hx : x ∈ W) :
    ∃ k, Checked p q τ d M k (g x) :=
  (use x hx _ (h.legal x hx).2 (h.angle x hx) _ _).2 (h.reached x hx)

omit [NeZero n] in
theorem ordinary (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ V, Nondegenerate p q x) (sq : a ∈ RayBudget.square)
    (good : RayDirection.Good p q (dir a)) :
    ∃ W ⊆ V, ∃ g, V.card ≤ n + W.card ∧ Placement p q a W g := by
  have few : multiplicity p q (Domain p q ∩ ∅) a < (↑(0+1 : ℕ) : ℝ≥0∞) := by
    simp [RayFoldDirections.multiplicity,RayPartition.number]
  obtain ⟨W,sub,g,size,h,_⟩ := place (JointUniversal.deliver hp hq sq good few) reg
  exact ⟨W,sub,g,by simpa using size,h⟩

theorem choose (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ U, Nondegenerate p q x) (tp : 0 < τ) (models : Valid p q d M)
    (ok : ∀ x ∈ U, safe p q τ d L x) (sub : V ⊆ U) (inside : Y ⊆ RayBudget.square)
    (free : (V.card : ℝ≥0∞) < 2^L * volume (Y \ B))
    {P : Plane → Prop} (ae : ∀ᵐ a ∂volume, P a) :
    ∃ a ∈ Y \ B, P a ∧ (∀ x ∈ V, Protected p q τ d M a x) ∧
      ∃ W ⊆ V, ∃ g, V.card ≤ n + W.card ∧ Placement p q a W g ∧
        (∀ x ∈ W, ∃ k, Checked p q τ d M k (g x)) ∧
        V.card ≤ n + 2 * (W.image g).card := by
  obtain ⟨A⟩ := exists_atlas hp hq 0
  obtain ⟨a,ha,miss,prop,good⟩ := available ok sub free (ae.and (RayPanels.generic A))
  have sq := inside ha.1
  have all (x) (hx : x ∈ V) : Protected p q τ d M a x :=
    protect hp hq tp models sq (fun e => miss (mem_iUnion₂.mpr ⟨x,hx,e⟩))
  obtain ⟨W,w,g,len,h⟩ := ordinary hp hq (fun x hx => reg x (sub hx)) sq good
  exact ⟨a,ha,prop,all,W,w,g,len,h,fun _ hx => terminal h (fun x hy => all x (w hy)) hx,
    len.trans (Nat.add_le_add_left (h.capacity W (Finset.Subset.refl _)) _)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakWindow
