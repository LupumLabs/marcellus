import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceFreeze
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTube
import Max.Hypotheses.PolyMax.Conditioned.Components

/-! # Common initial regions for all donors

Freeze the moving force and determinant test. The time variable
drops out, so even at high precision the cost is cubic in the
number of bits. These regions use the original array alone.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStationary

open MvPolynomial Electrostatics Conditioned Packing.Charts Parabolic Set
open JointWeakDeleteSpine JointMixedForm JointMixedDetector JointMixedTolerance
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c : Chart Space}

def small (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) :=
  near p q (((2:ℝ)^L)⁻¹/1024)

def cell (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) :=
  connectedComponentIn (near p q ((2:ℝ)^L)⁻¹)

theorem local_count (act : ∃ i, q i ≠ 0) (L : ℕ) (center : ∃ i, p i = c.center) (u : Patch)
    (good : ∀ x ∈ u.region c, Domain p c x ∧ ∀ i, dist x c.center ≤ 2 * dist x (p i))
    {T : Finset Space} (mem : ∀ x ∈ T, x ∈ u.region c) (low : ∀ x ∈ T, x ∈ small p q L)
    (sep : InjOn (cell p q L) (T : Set Space)) :
    T.card ≤ (JointMixedDetector.degree L + 4)^3 := by
  have sign : Aligned q q := fun i => (le_total 0 (q i)).imp (fun h => ⟨h,h⟩) (fun h => ⟨h,h⟩)
  have line (t : ℝ) : load q q t = q := by simp [load]
  obtain ⟨R,d,test⟩ := JointMixedDetector.test c p sign (fun _ _ => by rwa [line]) center L
    (by omega : 2^0 ≤ 77*(L+55))
  obtain ⟨Q,deg,ev⟩ := JointSliceFreeze.freeze R (1/2)
  have detect (z : Parameter) (hz : point c.center z ∈ u.region c) :
      (point c.center z ∈ small p q L → 0 < eval z Q) ∧
      (0 < eval z Q → point c.center z ∈ near p q ((2:ℝ)^L)⁻¹) := by
    rw [ev]
    have det := test (pack (1/2,z)) (by change (1/2:ℝ) ∈ Ioo (0:ℝ) 1; constructor <;> norm_num)
      (by change (1/2:ℝ) ∈ Ioo (0:ℝ) 1; constructor <;> norm_num) (good _ hz).1 (good _ hz).2
    rw [line] at det
    exact det
  let U := point c.center ⁻¹' u.region c ∩ {z | 0 < eval z Q}
  have sub : point c.center '' U ⊆ near p q ((2:ℝ)^L)⁻¹ := by
    rintro _ ⟨z,⟨hz,ok⟩,rfl⟩
    exact (detect z hz).2 ok
  choose z eq using fun x : T => Parabolic.surjective c.center x.val
  have inside (x : T) : point c.center (z x) ∈ u.region c := eq x ▸ mem _ x.property
  have pass (x : T) : 0 < eval (z x) Q := (detect _ (inside x)).1 (eq x ▸ low _ x.property)
  have hu (x : T) : z x ∈ U := ⟨inside x,pass x⟩
  suffices Function.Injective (fun x : T => connectedComponentIn U (z x)) by
    simpa using u.count c (deg.trans d) inside pass this
  intro x y h
  have hy : z y ∈ connectedComponentIn U (z x) := by
    rw [show connectedComponentIn U (z x) = connectedComponentIn U (z y) from h]
    exact mem_connectedComponentIn (hu y)
  have here := connectedComponentIn_mono _ sub
    ((Parabolic.continuous c.center).mapsTo_connectedComponentIn (hu x) hy)
  rw [eq x,eq y] at here
  exact Subtype.ext (sep x.property y.property (connectedComponentIn_eq here))

theorem count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ L : ℕ, ∀ T : Finset Space, (∀ x ∈ T, x ∈ small p q L) →
      InjOn (cell p q L) (T : Set Space) → T.card ≤ K*n*(L+1)^3 := by
  obtain ⟨M,patch⟩ := patches
  refine ⟨31*M*850000^3,?_⟩
  intro n _ p q act L T low sep
  calc
    _ ≤ 31*n * (M * (JointMixedDetector.degree L + 4)^3) := by
      apply count_sites (NeZero.pos n) p (fun x hx => (low x hx).1.1)
      intro c U sub fit
      rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · simp
      obtain ⟨_,h⟩ := fit x hx
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h.center
      obtain ⟨A,size,cover,good⟩ := patch p c U fit
      apply JointMixedTube.cover_count (fun u x => x ∈ u.region c) size cover
      intro u hu V vu mem
      have st := vu.trans sub
      exact local_count act L ⟨i,hi⟩ u (good u hu) mem (fun _ hy => low _ (st hy)) (sep.mono st)
    _ ≤ 31*n * (M * (850000 * (L+1))^3) := by
      have le : JointMixedDetector.degree L + 4 ≤ 850000 * (L+1) := by
        unfold JointMixedDetector.degree
        omega
      gcongr
    _ = _ := by ring

theorem inventory :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ (L : ℕ) (T : Finset Space),
      ((T.filter (· ∈ small p q L)).image (cell p q L)).card ≤ K*n*(L+1)^3 := by
  obtain ⟨K,h⟩ := count
  refine ⟨K,?_⟩
  intro n _ p q act L T
  let A := T.filter (· ∈ small p q L)
  let B := A.image (cell p q L)
  choose x hx eq using fun U : B => Finset.mem_image.mp U.property
  have inj : Function.Injective x := fun U V e =>
    Subtype.ext ((eq U).symm.trans ((congrArg (cell p q L) e).trans (eq V)))
  let R := Finset.univ.image x
  have size : R.card = B.card := by simp [R,Finset.card_image_of_injective _ inj]
  refine size.ge.trans (h (p := p) act L R ?_ ?_)
  · intro y hy
    obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (hx U)).2
  intro y hy z hz same
  obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hz
  exact congrArg x (Subtype.ext ((eq U).symm.trans (same.trans (eq V))))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStationary
