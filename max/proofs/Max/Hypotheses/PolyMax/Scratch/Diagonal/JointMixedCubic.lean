import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSandwich
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTraverse

/-! # Cubic cost in the spatial precision for a moving locus

Compose the time variable with a polynomial making about L+1
traversals of the open interval. The test polynomials still have
degree O(L+1). Each separated component then contributes about
L+1 distinct witnesses to the four-dimensional component bound.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTube

open Electrostatics Conditioned Packing.Charts Parabolic Set
open JointMixedForm JointMixedDetector
open JointMixedTraverse MvPolynomial
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space}

/-- A cover can be made in the projection even when the labels themselves
live in a larger space. -/
theorem cover_count {α β : Type*} {T : Finset α} {A : Finset β} {m k : ℕ}
    (fits : β → α → Prop) (size : A.card ≤ m)
    (all : ∀ x ∈ T, ∃ a ∈ A, fits a x)
    (each : ∀ a ∈ A, ∀ U ⊆ T, (∀ x ∈ U, fits a x) → U.card ≤ k) :
    T.card ≤ m * k := by
  let block (a) := T.filter (fits a)
  have sub : T ⊆ A.biUnion block := by
    intro x hx
    obtain ⟨a,ha,h⟩ := all _ hx
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hx,h⟩⟩
  calc
    T.card ≤ ∑ a ∈ A, (block a).card := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, k := Finset.sum_le_sum fun a ha =>
      each a ha _ (Finset.filter_subset _ _) fun _ hx => (Finset.mem_filter.mp hx).2
    _ = A.card * k := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right k size

theorem arbitrary :
    ∃ C : ℕ, ∀ {n d : ℕ} [NeZero n] {p : Fin n → Space} {X Y : Set (ℝ × Space)},
      JointMixedSandwich.Detects p X Y d → ∀ T : Finset (ℝ × Space),
      (∀ w ∈ T, w ∈ X) → InjOn (connectedComponentIn Y) (T : Set (ℝ × Space)) →
      T.card ≤ C * n * (d+6)^4 := by
  obtain ⟨M,patch⟩ := patches
  refine ⟨31*M,?_⟩
  intro n d _ p X Y h T low sep
  let P := Finset.univ.image p
  have ne : P.Nonempty := ⟨_,Finset.mem_image_of_mem p (Finset.mem_univ 0)⟩
  obtain ⟨A,size,all⟩ := Packing.Charts.cover P ne
  have site : P.card ≤ n := Finset.card_image_le.trans (by simp)
  have small : A.card ≤ 31*n := by omega
  let fits (c : Chart Space) (w : ℝ × Space) := ∃ r, Fits P c w.2 r
  have incl (w) (hw : w ∈ T) : ∃ c ∈ A, fits c w := by
    obtain ⟨x,hx,minimal⟩ := P.exists_min_image (dist w.2) ne
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    have pos : 0 < dist w.2 x := dist_pos.mpr fun e => (h.domain _ (low _ hw)).2 i (e.trans hi.symm)
    obtain ⟨c,hc,g⟩ := all w.2 _ pos ⟨x,hx,rfl⟩ minimal
    exact ⟨c,hc,_,g⟩
  calc
    T.card ≤ 31*n * (M * (d + 6)^4) := by
      apply cover_count fits small incl
      intro c _ U sub fit
      rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · simp
      obtain ⟨_,fitx⟩ := fit x hx
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp fitx.center
      have lifts : ∀ y ∈ U.image Prod.snd, ∃ r, Fits P c y r := by
        intro y hy
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
        exact fit w hw
      obtain ⟨B,sz,covers,good⟩ := patch p c _ lifts
      apply cover_count (fun u w => w.2 ∈ u.region c) sz
        (fun w hw => covers _ (Finset.mem_image_of_mem Prod.snd hw))
      intro u hu V vu mem
      have st := vu.trans sub
      exact JointMixedSandwich.local_count h ⟨i,hi⟩ u (good u hu) mem (fun _ hw => low _ (st hw)) (sep.mono st)
    _ = _ := by ring

variable {A B : Set (ℝ × Space)} {k d : ℕ}

theorem detect (dom : ∀ w ∈ A, w.1 ∈ Ioo (0:ℝ) 1 ∧ ∀ i, w.2 ≠ p i)
    (cut : ∀ c : Chart Space, (∃ i, p i = c.center) → ∃ R S : MvPolynomial Coord ℝ,
      R.totalDegree + S.totalDegree ≤ d ∧
      ∀ a : Params, a none ∈ Ioo (0:ℝ) 1 → clock k (a none) ∈ Ioo (0:ℝ) 1 →
        Domain p c (position c a) →
        (∀ i, dist (position c a) c.center ≤ 2 * dist (position c a) (p i)) →
        ((clock k (a none),position c a) ∈ A → 0 < eval a R ∧ 0 < eval a S) ∧
        (0 < eval a R ∧ 0 < eval a S → (clock k (a none),position c a) ∈ B)) :
    JointMixedSandwich.Detects p (pull k A) (pull k B) (d + 2 * 2^k) := by
  have inTime : Within A := fun w h => (dom w h).1
  refine ⟨fun w hw => ⟨within inTime k w hw,(dom _ hw).2⟩,fun c center => ?_⟩
  obtain ⟨R,S,deg,h⟩ := cut c center
  obtain ⟨W,hw,ew⟩ := (Form.timing k).mul (((Form.const 1).mono
    (Nat.zero_le (2^k))).sub (Form.timing k))
  refine ⟨W*R,S,(Nat.add_le_add_right (totalDegree_mul ..) _).trans ?_,fun a ha g close => ?_⟩
  · omega
  have ht : a none ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2.le⟩
  have le := admits k ht
  have wall : 0 < eval a W ↔ clock k (a none) ∈ Ioo (0:ℝ) 1 := by
    rw [ew a ht]
    constructor
    · intro pos
      exact ⟨pos_of_mul_pos_left pos (sub_nonneg.mpr le.2),
        sub_pos.mp (pos_of_mul_pos_right pos le.1)⟩
    exact fun w => mul_pos w.1 (sub_pos.mpr w.2)
  rw [map_mul]
  constructor
  · intro hit
    have t := inTime _ hit
    obtain ⟨l,r⟩ := (h a ha t g close).1 hit
    exact ⟨mul_pos (wall.mpr t) l,r⟩
  rintro ⟨l,r⟩
  have nonneg : 0 ≤ eval a W := by
    rw [ew a ht]
    exact mul_nonneg le.1 (sub_nonneg.mpr le.2)
  have pos := pos_of_mul_pos_right l nonneg
  have t := wall.mp (pos_of_mul_pos_left l pos.le)
  exact (h a ha t g close).2 ⟨pos,r⟩

def turns (L : ℕ) := Nat.log 2 (L+1)

theorem allowed (L : ℕ) : 2^turns L ≤ L+1 :=
  Nat.pow_log_le_self 2 (by omega)

theorem cubic :
    ∃ C : ℕ, ∀ {n L d H : ℕ} [NeZero n] {p : Fin n → Space} {A B : Set (ℝ × Space)},
      Within A → Within B → A ⊆ B →
      JointMixedSandwich.Detects p (pull (turns L) A) (pull (turns L) B) d →
      d+6 ≤ H*(L+1) → ∀ T : Finset (ℝ × Space), (∀ w ∈ T, w ∈ A) →
      InjOn (connectedComponentIn B) (T : Set (ℝ × Space)) →
      T.card ≤ C*H^4*n*(L+1)^3 := by
  obtain ⟨C,count⟩ := arbitrary
  refine ⟨2*C,?_⟩
  intro n L d H _ p A B inner outer sub detector deg T mem sep
  obtain ⟨U,sz,inc,inj⟩ := copies inner outer sub T mem sep (turns L)
  have le := count detector U inc inj
  have many : L+1 ≤ 2 * 2^turns L := by
    simpa only [turns,pow_succ'] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L+1)).le
  apply le_of_mul_le_mul_left _ (by omega : 0 < L+1)
  calc
    _ ≤ (2*2^turns L)*T.card := Nat.mul_le_mul_right _ many
    _ = 2*U.card := by rw [sz,mul_assoc]
    _ ≤ 2*(C*n*(H*(L+1))^4) := Nat.mul_le_mul_left _ (le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left deg 4)))
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTube
