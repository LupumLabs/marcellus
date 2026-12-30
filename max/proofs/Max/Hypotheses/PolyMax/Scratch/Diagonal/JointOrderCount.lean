import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderDetector
import Max.Hypotheses.PolyMax.Conditioned.Components

/-! # Simultaneous chambers cost only cubic order in the bit precision -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCount

open Electrostatics Conditioned Packing.Charts Parabolic SignSpread.EventModel Set MvPolynomial
open JointOrderDetector

set_option autoImplicit false
noncomputable section

private theorem positive {A B : Poly} {K : Set Parameter} {x y : Parameter}
    (h : IsPreconnected K) (hx : x ∈ K) (hy : y ∈ K) (ax : 0 < eval x A)
    (good : ∀ z ∈ K, 0 < eval z (A*B)) : 0 < eval y A ∧ 0 < eval y B := by
  have pos (z) (hz : z ∈ K) : 0 < eval z A * eval z B := by simpa using good z hz
  have left : 0 < eval y A := by
    by_contra! low
    obtain ⟨z,hz,e⟩ := h.intermediate_value hy hx A.continuous_eval.continuousOn
      (show (0:ℝ) ∈ Icc (eval y A) (eval x A) from ⟨low,ax.le⟩)
    change eval z A = 0 at e
    exact (ne_of_gt (pos _ hz)) (by rw [e,zero_mul])
  exact ⟨left,pos_of_mul_pos_right (pos _ hy) left.le⟩

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q R : Fin n → ℝ}
  {c : Chart Space} {k : Axis} {T : Finset Space}

omit [NeZero n] in
theorem triple {W V : Set Space} (u : Patch)
    (good : ∀ x ∈ u.region c, Domain p c x ∧ ∀ i, dist x c.center ≤ 2 * dist x (p i))
    (mem : ∀ x ∈ T, x ∈ u.region c) (low : ∀ x ∈ T, x ∈ W)
    (sep : InjOn (connectedComponentIn V) (T : Set Space))
    {A B C : Poly} (d : A.totalDegree + B.totalDegree + C.totalDegree ≤ size m)
    (test : ∀ z : Parameter, let x := point c.center z
      Domain p c x → (∀ i, dist x c.center ≤ 2 * dist x (p i)) →
      let pass := 0 < eval z A ∧ 0 < eval z B ∧ 0 < eval z C
      (x ∈ W → pass) ∧ (pass → x ∈ V)) :
    T.card ≤ (size m + 4)^3 := by
  let U := point c.center ⁻¹' u.region c ∩ {z | 0 < eval z (A*(B*C))}
  choose z eq using fun x : T => Parabolic.surjective c.center x.val
  have inside (x : T) : point c.center (z x) ∈ u.region c := eq x ▸ mem _ x.property
  have pass (x : T) : 0 < eval (z x) A ∧ 0 < eval (z x) B ∧ 0 < eval (z x) C :=
    (test (z x) (good _ (inside x)).1 (good _ (inside x)).2).1 (eq x ▸ low _ x.property)
  have hu (x : T) : z x ∈ U := ⟨inside x,by
    rw [mem_setOf_eq,map_mul,map_mul]
    exact mul_pos (pass x).1 (mul_pos (pass x).2.1 (pass x).2.2)⟩
  suffices Function.Injective (fun x : T => connectedComponentIn U (z x)) by
    have deg : (A*(B*C)).totalDegree ≤ size m :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (totalDegree_mul ..) _).trans
        (by rw [← add_assoc]; exact d))
    simpa using u.count c deg inside (fun x => (hu x).2) this
  intro x y same
  let K := connectedComponentIn U (z x)
  have hx : z x ∈ K := mem_connectedComponentIn (hu x)
  have hy : z y ∈ K := by
    rw [show K = connectedComponentIn U (z y) from same]
    exact mem_connectedComponentIn (hu y)
  have both (w) (hw : w ∈ K) : 0 < eval w A ∧ 0 < eval w (B*C) :=
    positive isPreconnected_connectedComponentIn hx hw (pass x).1
      (fun _ h => (connectedComponentIn_subset _ _ h).2)
  have sub : point c.center '' K ⊆ V := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨g,e⟩ := good _ (connectedComponentIn_subset _ _ hw).1
    exact (test w g e).2 ⟨(both w hw).1,positive isPreconnected_connectedComponentIn hx hw
      (pass x).2.1 (fun _ h => (both _ h).2)⟩
  have pc : IsPreconnected K := isPreconnected_connectedComponentIn
  have link := (pc.image (point c.center)
    (Parabolic.continuous _).continuousOn).subset_connectedComponentIn
    (show x.val ∈ point c.center '' K from ⟨_,hx,eq x⟩) sub (show y.val ∈ point c.center '' K from
      ⟨_,hy,eq y⟩)
  exact Subtype.ext (sep x.property y.property (connectedComponentIn_eq link))

theorem local_count (live : ∃ i, q i ≠ 0) (a : ∃ i, (Q-q) i ≠ 0) (b : ∃ i, (R-q) i ≠ 0)
    (center : ∃ i, p i = c.center) (u : Patch)
    (good : ∀ x ∈ u.region c, Domain p c x ∧ ∀ i, dist x c.center ≤ 2 * dist x (p i))
    (mem : ∀ x ∈ T, x ∈ u.region c) (low : ∀ x ∈ T, Witness p q Q R k m x)
    (sep : InjOn (connectedComponentIn (chamber p q Q R k m)) (T : Set Space)) :
    T.card ≤ (size m + 4)^3 := by
  obtain ⟨A,B,C,d,test⟩ := detect c p live a b center k m
  exact triple u good mem low sep d test

theorem count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q R : Fin n → ℝ},
      (∃ i, q i ≠ 0) → (∃ i, (Q-q) i ≠ 0) → (∃ i, (R-q) i ≠ 0) →
      ∀ (k : Axis) (m : ℕ) (T : Finset Space), (∀ x ∈ T, Witness p q Q R k m x) →
      InjOn (connectedComponentIn (chamber p q Q R k m)) (T : Set Space) →
      T.card ≤ K*n*(m+1)^3 := by
  obtain ⟨M,patch⟩ := patches
  refine ⟨31*M*6400000^3,?_⟩
  intro n _ p q Q R live a b k m T low sep
  calc
    _ ≤ 31*n * (M * (size m + 4)^3) := by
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
      exact local_count live a b ⟨i,hi⟩ u (good u hu) mem (fun _ hy => low _ (st hy)) (sep.mono st)
    _ ≤ 31*n * (M * (6400000 * (m+1))^3) := by
      have le : size m + 4 ≤ 6400000 * (m+1) := by
        unfold JointOrderDetector.size JointMixedDetector.degree JointMixedSliceGain.precision
        omega
      gcongr
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCount
