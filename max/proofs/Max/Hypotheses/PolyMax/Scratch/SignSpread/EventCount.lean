import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventZeros
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTrial
import Max.Hypotheses.PolyMax.Conditioned

/-! # Count singular positions by spatial clearance

Each position may use its own radius and closest site. The number of
source strengths is unrestricted, with one specified varying label.
Only the relative precision and threshold must be shared. This counts
singularities along the entire strength line.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventCount

open Metric Topology Conditioned Parabolic Packing.Charts EventModel EventZeros EventTrial

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {δ : ℝ} {c : Chart Space}

structure Ball (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) (r : ℝ) : Prop where
  zero : Vanishing p q i x
  pos : 0 < r
  small : ∀ j, r ≤ dist x (p j)/8
  only : ∀ y, dist x y ≤ 2*r → Vanishing p q i y → y = x

def Robust (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (L : ℕ) (δ : ℝ) (x : Space) :=
  ∃ r, Ball p q i x r ∧
    (∀ w, Near p x w (7*((2:ℝ)^L)⁻¹) → 0 < score p q i x w δ) ∧
    ∀ y, dist x y = r → ∀ w, Near p y w (7*((2:ℝ)^L)⁻¹) → score p q i y w δ ≤ 0

def cost (L : ℕ) := 25920*(L+1)+264

theorem chart [DecidableEq Space] (T : Finset Space)
    (good : ∀ x ∈ T, Robust p q i L δ x)
    (fit : ∀ x ∈ T, ∃ r, Fits (Finset.univ.image p) c x r) :
    T.card ≤ cost L ^ 3 := by
  choose gap h using fun x : T => fit x x.property
  choose r cert high low using fun x : T => good x x.property
  let K (x : T) := closedBall x.val (r x)
  have near (x : T) (y) (hy : y ∈ K x) : dist x.val y ≤ r x :=
    (dist_comm _ _).le.trans (mem_closedBall.mp hy)
  have dm (x : T) (y) (hy : y ∈ K x) : Domain p c y := by
    obtain ⟨v,hv,eq⟩ := (h x).realized
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact domain_of_fits (h x) ((near x _ hy).trans (eq ▸ (cert x).small j))
  obtain ⟨Q,deg,ev⟩ := test c p q i δ L
  suffices Fintype.card T ≤ cost L ^ Fintype.card Axis by simpa [Axis] using this
  refine peak_bound (D := cost L) (by unfold cost; omega) deg
    (fun x => Parabolic.proper c.center (isCompact_closedBall x.val (r x))) ?_ ?_ ?_
  · intro x z hz pass
    obtain ⟨w,hw,iff⟩ := ev z (dm x _ hz)
    rcases (near x _ hz).eq_or_lt with eq|lt
    · exact ((low x _ eq w hw).not_gt (iff.mp pass)).elim
    exact (Parabolic.continuous c.center).continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds_of_mem (mem_ball.mpr ((dist_comm _ _).le.trans_lt lt)))
  · intro x
    obtain ⟨z,eq⟩ := Parabolic.surjective c.center x.val
    have mem : point c.center z ∈ K x := by
      rw [eq]
      exact mem_closedBall_self (cert x).pos.le
    obtain ⟨w,hw,iff⟩ := ev z (dm x _ mem)
    refine ⟨z,mem,iff.mpr ?_⟩
    rw [eq] at hw ⊢
    exact high x w hw
  intro x y z hx hy _
  have d := dist_triangle_right x.val y.val (point c.center z)
  have a := near x _ hx
  have b := near y _ hy
  apply Subtype.ext
  rcases le_total (r x) (r y) with le|le
  · exact (cert y).only _ (by rw [dist_comm]; linarith) (cert x).zero
  · exact ((cert x).only _ (by linarith) (cert y).zero).symm

theorem count (T : Finset Space) (good : ∀ x ∈ T, Robust p q i L δ x) :
    T.card ≤ 31*n*cost L ^ 3 := by
  classical
  have off (x) (hx : x ∈ T) : ∀ j, x ≠ p j := (good x hx).choose_spec.1.zero.1
  exact count_sites (Nat.zero_lt_of_lt i.isLt) p off fun _ U sub fit =>
    chart U (fun x hx => good x (sub hx)) fit

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventCount
