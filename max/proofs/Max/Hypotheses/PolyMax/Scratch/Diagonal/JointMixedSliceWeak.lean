import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceFrame
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCorridorSigns

/-! # At least one of two factors is small at each surviving fold

One test uses the transverse stretch and the component of the
time column along the kernel. Unlike the four-equation test this
does not depend on the curvature of the fold. The transfer field
is measured with the time available at the observation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceWeak

open Electrostatics Conditioned SignSpread FoldSpectral EventModel
open JointWeakDeleteGeneric JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointMixedNetwork JointMixedStar JointMixedScales JointMixedScaleBudget JointMixedComponent
open JointMixedSliceMap JointMixedSliceSpeed JointMixedSliceChannel JointMixedRegularTest
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m l k : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {j : Fin n}
  {T : Finset Space} {I : Finset (Fin n)} {S : Tests} {F : Finset (Edge n)} {e : Edge n}
  {a : ℕ × ℕ} {w : Point} {E : Axes}

theorem product (s : w ∈ singular p q Q)
    (f : Frame (fderiv ℝ (field p (load q Q w.1)) w.2) E)
    (small : ∀ v : Axis, |minor p q Q v w| < tol m * slope p (load q Q w.1) w.2 ^ 3) :
    let J := fderiv ℝ (field p (load q Q w.1)) w.2
    let V := field p (Q-q) w.2
    ‖J‖^2 * |⟪E 1,rate p q Q w • V⟫| < 2 * tol m * slope p (load q Q w.1) w.2 ^ 3 := by
  obtain ⟨v,hv⟩ := JointMixedSliceFrame.coordinate E
  have h := small v
  rw [minor,sectionAt,JointMixedSliceFrame.at_fold f s.2.2,abs_mul,abs_mul,abs_neg,
    abs_of_nonneg (sq_nonneg _)] at h
  dsimp only
  linarith only [lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv (by positivity)) h]

private theorem split_small {σ D V : ℝ} (hp : 0 < σ) (bits : 3*l+1 ≤ m)
    (small : D^2 * V < 2 * tol m * σ^3) :
    (2:ℝ)^l * D < σ ∨ (2:ℝ)^l * V < σ := by
  by_contra! big
  have cost : (2:ℝ) * (2^l)^3 ≤ 2^m := by
    rw [← pow_mul,mul_comm,← pow_succ,mul_comm l]
    exact pow_le_pow_right₀ (by norm_num) bits
  have low : σ^3 ≤ (2:ℝ)^m * (D^2*V) / 2 := by
    have dv : 0 < V := pos_of_mul_pos_right (hp.trans_le big.2) (by positivity : (0:ℝ) ≤ 2^l)
    calc
      _ = σ^2 * σ := by ring
      _ ≤ ((2:ℝ)^l*D)^2 * (2^l*V) :=
        mul_le_mul (pow_le_pow_left₀ hp.le big.1 _) big.2 hp.le (sq_nonneg _)
      _ = 2 * ((2:ℝ)^l)^3 * (D^2*V) / 2 := by ring
      _ ≤ _ := by gcongr
  rw [tol,← div_eq_mul_inv,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at small
  linarith only [low,small]

theorem weak (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k S F) (he : e ∈ F) (ha : a ∈ S) (pos : 0 < a.2)
    (hw : w ∈ e.2) (s : w ∈ singular p q (merge q e.1 j))
    (f : Frame (fderiv ℝ (field p (load q (merge q e.1 j) w.1)) w.2) E)
    (bits : 3*l+1 ≤ a.1) :
    let c := load q (merge q e.1 j) w.1
    let b := merge q e.1 j - q
    (2:ℝ)^l * ‖fderiv ℝ (field p c) w.2‖ < slope p c w.2 ∨
      (2:ℝ)^l * room w.1 * |⟪E 1,field p b w.2⟫| < span p c b w.2 (room w.1) := by
  have live := JointMixedRegions.active (r.prepared.active e.1)
    (Finset.mem_erase.mp (hi (Finset.mem_sigma.mp (h.mixed he)).1)).1 _ s.1
  have sp := slope_pos live s.2.1.1
  have rp := (room_bounds s.1).1
  have mp := positive s.2.1.1 live (merge q e.1 j - q) (room w.1)
  have prod := product s f (JointMixedCorridor.time_thin r big hi h he ha pos hw s.1.1)
  rcases split_small sp bits prod with low|low
  · exact Or.inl low
  right
  rw [rate,speed,real_inner_smul_right,abs_mul,abs_of_pos (mul_pos (div_pos sp mp) rp)] at low
  apply lt_of_mul_lt_mul_left _ sp.le
  rw [← div_lt_iff₀ mp]
  exact lt_of_eq_of_lt (by ring) low

theorem fine (r : Ready p q) (big : Hub q j) (hi : I ⊆ senders j)
    (h : AtScales p q j T I k (tests n 18) F) (he : e ∈ F) (hw : w ∈ e.2)
    (s : w ∈ singular p q (merge q e.1 j))
    (f : Frame (fderiv ℝ (field p (load q (merge q e.1 j) w.1)) w.2) E) :
    let c := load q (merge q e.1 j) w.1
    let b := merge q e.1 j - q
    (2:ℝ)^(3*n^18) * ‖fderiv ℝ (field p c) w.2‖ < slope p c w.2 ∨
      (2:ℝ)^(3*n^18) * room w.1 * |⟪E 1,field p b w.2⟫| < span p c b w.2 (room w.1) := by
  exact weak r big hi h he (includes n (le_refl 18))
    (pow_pos (Nat.pos_of_ne_zero (NeZero.ne n)) _) hw s f (l := 3*n^18) (by unfold probe; dsimp; omega)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceWeak
