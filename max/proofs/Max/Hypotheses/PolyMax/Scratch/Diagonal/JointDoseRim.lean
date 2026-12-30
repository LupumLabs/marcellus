import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseStrong
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderRim

/-! # Extremal roots with a visible column and enough charge

Use the chamber cut by the relative charge test as well as
visibility. Each class contributes at most two extremal roots.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRim

open Electrostatics Conditioned Packing.Charts Parabolic SignSpread.EventModel Set
open JointOrderDetector JointOrderCurve JointOrderPhysical JointOrderCoord
open JointDoseStrong JointOrderRim
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {T : Finset Space} {x y : Space} {k : Axis}

theorem count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → (∃ i, (Q-q) i ≠ 0) →
      ∀ (k : Axis) (m : ℕ) (T : Finset Space), (∀ x ∈ T, Test p q Q k m x) →
      InjOn (connectedComponentIn (room p q Q k m)) (T : Set Space) →
      T.card ≤ K*n*(m+1)^3 := by
  obtain ⟨M,patch⟩ := patches
  refine ⟨31*M*25600000^3,?_⟩
  intro n _ p q Q live a k m T low sep
  calc
    _ ≤ 31*n * (M * (size (index m) + 4)^3) := by
      apply count_sites (NeZero.pos n) p (fun x hx => (low x hx).1.1)
      intro c U sub fit
      rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · simp
      obtain ⟨_,h⟩ := fit x hx
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h.center
      obtain ⟨A,sz,cover,good⟩ := patch p c U fit
      apply JointMixedTube.cover_count (fun u x => x ∈ u.region c) sz cover
      intro u hu V vu mem
      have st := vu.trans sub
      obtain ⟨D,E,F,sz',spec⟩ := JointDoseStrong.detect live a (c := c)
        (show ∃ l, p l = c.center from ⟨i,hi⟩) k m
      exact JointOrderCount.triple (W := {w | Test p q Q k m w}) u (good u hu) mem
        (fun _ hy => low _ (st hy)) (sep.mono st) sz' spec
    _ ≤ 31*n * (M * (25600000 * (m+1))^3) := by
      have le : size (index m) + 4 ≤ 25600000 * (m+1) := by
        unfold JointOrderDetector.size JointMixedDetector.degree JointMixedSliceGain.precision
        unfold index
        omega
      gcongr
    _ = _ := by ring

def rim (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (m : ℕ)
    (T : Finset Space) (s : Bool) :=
  T.filter fun x => Test p q Q k m x ∧
    ∀ y ∈ T, Test p q Q k m y → y ∈ connectedComponentIn (room p q Q k m) x →
      ¬ below s (y k) (x k)

theorem cost :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → (∃ i, (Q-q) i ≠ 0) →
      ∀ (k : Axis) (m : ℕ) (T : Finset Space) (s : Bool), (rim p q Q k m T s).card ≤
        K*n*(m+1)^3 := by
  obtain ⟨K,cap⟩ := count
  refine ⟨K,?_⟩
  intro n _ p q Q live a k m T s
  apply cap live a k m _ (fun _ hx => (Finset.mem_filter.mp hx).2.1)
  intro x hx y hy same
  obtain ⟨tx,wx,nx⟩ := Finset.mem_filter.mp hx
  obtain ⟨ty,wy,ny⟩ := Finset.mem_filter.mp hy
  have xy : y ∈ connectedComponentIn (room p q Q k m) x :=
    same.symm ▸ mem_connectedComponentIn (inside live wy)
  have yx : x ∈ connectedComponentIn (room p q Q k m) y :=
    same ▸ mem_connectedComponentIn (inside live wx)
  have u := nx _ ty wy xy
  have v := ny _ tx wx yx
  have op := opened a p k m
  obtain ⟨C,sub,cp,pc,mx,my,_⟩ := bridge op (inside live wx) xy xy
  have inc := sub.trans inter_subset_left
  have inj := (lifted live a cp pc inc mx wx.1).2.2
  suffices sameHeight : x k = y k from
    congrArg Prod.snd (inj (start inc mx wx.1) (start inc my wy.1) sameHeight)
  cases s <;> simp only [below,Bool.false_eq_true,if_true,if_false,not_lt] at u v <;> exact
    le_antisymm (by assumption) (by assumption)

theorem flanks (live : ∃ i, q i ≠ 0) (a : ∃ i, (Q-q) i ≠ 0)
    (tx : x ∈ T) (hx : Test p q Q k m x)
    (out : ∀ s, x ∉ rim p q Q k m T s) :
    ∃ K ⊆ room p q Q k m, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧
      ∃ l ∈ K, ∃ u ∈ K, l ∈ T ∧ u ∈ T ∧ Equilibrium p q l ∧ Equilibrium p q u ∧
        l k < x k ∧ x k < u k := by
  have seek (s) : ∃ y ∈ T, Test p q Q k m y ∧
      y ∈ connectedComponentIn (room p q Q k m) x ∧ below s (y k) (x k) := by
    by_contra! no
    exact out s (Finset.mem_filter.mpr ⟨tx,hx,no⟩)
  obtain ⟨l,tl,wl,hl,lo⟩ := seek true
  obtain ⟨u,tu,wu,hu,hi⟩ := seek false
  have op := opened a p k m
  obtain ⟨K,sub,cp,pc,mx,ml,mu⟩ := bridge op (inside live hx) hl hu
  exact ⟨K,sub,cp,pc,mx,l,ml,u,mu,tl,tu,wl.1,wu.1,lo,hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRim
