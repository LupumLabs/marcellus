import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar directional information in two Schur actions and a pair of
indistinguishable positive contractions. All statements concern abstract finite
compressions. Spatial registration of a hanging patch is a separate premise. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability

set_option autoImplicit false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- One retained coordinate x coupled to the first of two eliminated coordinates. -/
def form (k h s b d u v x : F) : F :=
  k*u^2 + 2*h*u*v + s*v^2 + 2*b*u*x + d*x^2

def schur (k h s b d : F) : F := d-b^2*s/(k*s-h^2)

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem complete (k h s b d u v x : F) (hk : k ≠ 0) (hdet : k*s-h^2 ≠ 0) :
    form k h s b d u v x =
      k*(u+(h*v+b*x)/k)^2 +
      ((k*s-h^2)/k)*(v-(h*b/(k*s-h^2))*x)^2 + schur k h s b d*x^2 := by
  unfold form schur
  field_simp [hk, hdet]
  ring

/-- Positive eliminated pivots make the scalar Schur sign necessary and sufficient. -/
theorem positive_form_iff (k h s b d : F) (hk : 0 < k) (hdet : 0 < k*s-h^2) :
    (∀ u v x, 0 ≤ form k h s b d u v x) ↔ 0 ≤ schur k h s b d := by
  constructor
  · intro hyp
    let v := h*b/(k*s-h^2)
    have hv := hyp (-((h*v+b)/k)) v 1
    rw [complete _ _ _ _ _ _ _ _ hk.ne' hdet.ne'] at hv
    have hu : -((h*v+b)/k)+(h*v+b*(1:F))/k = 0 := by rw [mul_one, neg_add_cancel]
    have hzero : v-h*b/(k*s-h^2)*(1:F) = 0 := by simp [v]
    rw [hu, hzero] at hv
    simpa using hv
  · intro hs u v x
    rw [complete _ _ _ _ _ _ _ _ hk.ne' hdet.ne']
    exact add_nonneg (add_nonneg (mul_nonneg hk.le (sq_nonneg _))
      (mul_nonneg (div_nonneg hdet.le hk.le) (sq_nonneg _))) (mul_nonneg hs (sq_nonneg _))

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Varying only the hidden diagonal has a signed, explicitly factored effect on the Schur value. -/
theorem schur_difference (k h s t b d : F) (hs : k*s-h^2 ≠ 0) (ht : k*t-h^2 ≠ 0) :
    schur k h t b d-schur k h s b d = b^2*h^2*(t-s)/((k*s-h^2)*(k*t-h^2)) := by
  unfold schur
  apply (eq_div_iff (mul_ne_zero hs ht)).mpr
  calc
    _ = (b^2*s/(k*s-h^2)*(k*s-h^2))*(k*t-h^2) -
        (b^2*t/(k*t-h^2)*(k*t-h^2))*(k*s-h^2) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hs, div_mul_cancel₀ _ ht]; ring

namespace Pair

def low : F := 21/200

def high : F := 1/2

def coupling : F × F := (1/20, 0)

def action (s : F) (y : F × F) : F × F :=
  ((21/200)*y.1+(1/10)*y.2, (1/10)*y.1+s*y.2)

def eliminated (s u v : F) : F := form (21/200) (1/10) s 0 0 u v 0

def shifted (s u v x : F) : F := form (21/200) (1/10) s (1/20) (1/20) u v x

def mass (u v x : F) : F := u^2+v^2+x^2

def physical (s u v x : F) : F := (27/100)*mass u v x + shifted s u v x

/-- The change to the unseen entry leaves both actual vectors B and KB, as well as D, unchanged. -/
def observations (s : F) : (F × F) × (F × F) × F := (coupling, action s coupling, 1/20)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem same_observations (s t : F) : observations s = observations t := by
  simp [observations, coupling, action]

/-- Every completion between the two examples obeys the eliminated spectral bounds.
The unshifted physical compression and its complement are positive quadratic forms. -/
theorem admissible {s : F} (hs : low ≤ s) (ht : s ≤ high) (u v x : F) :
    (1/200)*(u^2+v^2) ≤ eliminated s u v ∧
    eliminated s u v ≤ (73/100)*(u^2+v^2) ∧
    0 ≤ physical s u v x ∧ physical s u v x ≤ mass u v x := by
  unfold low at hs
  unfold high at ht
  have hlo := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg v)
  have hhi := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg v)
  unfold eliminated physical mass shifted form
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [sq_nonneg (u+v), hlo]
  · nlinarith only [sq_nonneg (u-v), sq_nonneg u, sq_nonneg v, hhi]
  · nlinarith only [sq_nonneg (u+v), sq_nonneg (u+x), sq_nonneg u, sq_nonneg v,
      sq_nonneg x, hlo]
  · nlinarith only [sq_nonneg (u-v), sq_nonneg (u-x), sq_nonneg u, sq_nonneg v,
      sq_nonneg x, hhi]

theorem opposite_schur :
    schur (21/200) (1/10) (low : F) (1/20) (1/20) = -169/820 ∧
    schur (21/200) (1/10) (high : F) (1/20) (1/20) = 7/340 ∧
    schur (21/200) (1/10) (low : F) (1/20) (1/20) < -1/100 ∧
    -1/100 < schur (21/200) (1/10) (high : F) (1/20) (1/20) := by
  norm_num [schur, low, high]

/-- The sparse vector (-1,1,1) crosses the physical 13/50 floor in the low
completion. All vectors meet that same floor in the high completion. -/
theorem opposite_physical :
    physical (low : F) (-1) 1 1 - (13/50)*mass (-1 : F) 1 1 = -1/100 ∧
    ∀ u v x : F, (13/50)*mass u v x ≤ physical high u v x := by
  constructor
  · norm_num [physical, mass, shifted, form, low]
  · have hh := (positive_form_iff (F := F) (23/200) (1/10) (51/100) (1/20) (3/50)
      (by norm_num) (by norm_num)).mpr (by norm_num [schur])
    intro u v x
    have hv := hh u v x
    unfold form at hv
    unfold physical mass shifted form high
    linarith only [hv]

/-- No predicate depending only on the common registered actions and D correctly
classifies the exact Schur target throughout this admissible one-parameter family. -/
theorem no_exact_classifier :
    ¬ ∃ decide : ((F × F) × (F × F) × F) → Prop, ∀ s : F, low ≤ s → s ≤ high →
      (decide (observations s) ↔ -1/100 ≤ schur (21/200) (1/10) s (1/20) (1/20)) := by
  rintro ⟨decide, hd⟩
  have bounds : (low : F) ≤ high := by norm_num [low, high]
  have ⟨_, _, hl, hh⟩ := opposite_schur (F := F)
  have yes := (hd high bounds le_rfl).mpr hh.le
  rw [same_observations (high : F) low] at yes
  exact hl.not_ge ((hd low le_rfl bounds).mp yes)

end Pair

namespace Direction

/-- The three directional moments BᵀB, BᵀKB and (KB)ᵀKB. -/
@[ext] structure Moments (F : Type*) where
  mass : F
  first : F
  second : F

def Moments.p (m : Moments F) : F := 200*m.first-m.mass

def Moments.h (m : Moments F) : F := 200*m.second-m.first

def trial (d : F) (m : Moments F) (z : F) : F :=
  d-200*m.mass + 2*z*m.p-z^2*m.h

variable {I : Type*} [Fintype I]

def moments (w k : I → F) : Moments F :=
  ⟨∑ i, w i, ∑ i, w i*k i, ∑ i, w i*k i^2⟩

def exactScore (d : F) (w k : I → F) : F := d-∑ i, w i/k i

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- In a spectral direction the certificate gap is an exact weighted squared residual. -/
theorem residual_gap (d : F) (w k : I → F) (hk : ∀ i, k i ≠ 0) (z : F) :
    exactScore d w k - trial d (moments w k) z = ∑ i, w i*(200-1/k i)*(1-k i*z)^2 := by
  have he (i : I) : w i*(200-1/k i)*(1-k i*z)^2 =
      w i*(200+2*z) - w i/k i - (w i*k i)*(400*z+z^2) + (w i*k i^2)*(200*z^2) := by
    field_simp [hk i]
    ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold exactScore trial Moments.p Moments.h moments
  ring

theorem trial_lower (d : F) (w k : I → F) (hw : ∀ i, 0 ≤ w i)
    (hk : ∀ i, 1/200 ≤ k i) (z : F) : trial d (moments w k) z ≤ exactScore d w k := by
  have pos (i : I) : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
  apply sub_nonneg.mp
  rw [residual_gap _ _ _ (fun i => (pos i).ne') _]
  apply Finset.sum_nonneg
  intro i _
  have hi : 1/k i ≤ 200 := (div_le_iff₀ (pos i)).mpr (by linarith [hk i])
  exact mul_nonneg (mul_nonneg (hw i) (sub_nonneg.mpr hi)) (sq_nonneg _)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem optimal_gap (d : F) (m : Moments F) (z : F) (hh : m.h ≠ 0) :
    trial d m (m.p/m.h)-trial d m z = m.h*(z-m.p/m.h)^2 := by
  unfold trial
  field_simp [hh]
  ring

/-- At the active spectral floor or at the reciprocal trial node the residual contributes zero. -/
theorem saturates_on_support (d : F) (w k : I → F) (hk : ∀ i, 0 < k i) (z : F)
    (support : ∀ i, w i = 0 ∨ k i = 1/200 ∨ k i*z = 1) :
    exactScore d w k = trial d (moments w k) z := by
  apply sub_eq_zero.mp
  rw [residual_gap _ _ _ (fun i => (hk i).ne') _]
  apply Finset.sum_eq_zero
  intro i _
  rcases support i with h | h | h
  · simp [h]
  · norm_num [h]
  · simp [h]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem curvature_sum (w k : I → F) : (moments w k).h = ∑ i, w i*k i*(200*k i-1) := by
  have he (i : I) : w i*k i*(200*k i-1) = (w i*k i^2)*200-w i*k i := by ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold Moments.h moments
  ring

/-- Zero curvature can occur with nonzero coupling. Every occupied mode is then at 1/200,
and every trial is already exact. -/
theorem zero_curvature_exact (d : F) (w k : I → F) (hw : ∀ i, 0 ≤ w i)
    (hk : ∀ i, 1/200 ≤ k i) (hh : (moments w k).h = 0) (z : F) :
    (∀ i, w i = 0 ∨ k i = 1/200) ∧ exactScore d w k = trial d (moments w k) z := by
  have pos (i : I) : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
  have nonneg (i : I) : 0 ≤ w i*k i*(200*k i-1) :=
    mul_nonneg (mul_nonneg (hw i) (pos i).le) (by linarith [hk i])
  rw [curvature_sum] at hh
  have support (i : I) : w i = 0 ∨ k i = 1/200 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg j).mp hh i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl ((mul_eq_zero.mp hz).resolve_right (pos i).ne')
    · exact Or.inr (by linarith)
  exact ⟨support, saturates_on_support _ _ _ pos _ (fun i => (support i).imp_right Or.inl)⟩

/-- Explicit two-atom realization, using nonnegative masses at the floor and at node k. -/
def twoAtoms (w₀ w₁ k : F) : Moments F :=
  ⟨w₀+w₁, w₀*(1/200)+w₁*k, w₀*(1/200)^2+w₁*k^2⟩

theorem two_atoms_exact (d w₀ w₁ k : F) (hk : k ≠ 0) :
    trial d (twoAtoms w₀ w₁ k) (1/k) = d-200*w₀-w₁/k := by
  unfold trial twoAtoms Moments.p Moments.h
  field_simp [hk]
  ring

/-- For centered moments u=Σw(k-a) and v=Σw(k-a)², the two-atom completion has
the three original raw moments. Its reciprocal-node trial attains the exact Schur score. -/
theorem two_atom_completion (d m u v : F) (hu : 0 < u) (hv : 0 < v)
    (variance : u^2 ≤ m*v) (cap : v ≤ (73/100-1/200)*u) :
    ∃ w₀ w₁ k : F, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 1/200 < k ∧ k ≤ 73/100 ∧
      twoAtoms w₀ w₁ k = ⟨m, m*(1/200)+u, m*(1/200)^2+2*(1/200)*u+v⟩ ∧
      trial d (twoAtoms w₀ w₁ k) (1/k) = d-200*w₀-w₁/k := by
  let w := u^2/v
  let k := 1/200+v/u
  have hwm : w ≤ m := (div_le_iff₀ hv).mpr variance
  have hk : 1/200 < k := lt_add_of_pos_right _ (div_pos hv hu)
  have hk' : v/u ≤ 73/100-1/200 := (div_le_iff₀ hu).mpr cap
  refine ⟨m-w, w, k, sub_nonneg.mpr hwm, div_nonneg (sq_nonneg _) hv.le, hk,
    by dsimp [k]; linarith, ?_, two_atoms_exact _ _ _ _ (by linarith)⟩
  apply Moments.ext
  · dsimp [twoAtoms]
    ring
  · dsimp [twoAtoms, w, k]
    field_simp [hu.ne', hv.ne']
    ring
  · dsimp [twoAtoms, w, k]
    field_simp [hu.ne', hv.ne']
    ring

/-- With matching raw moments, this attained two-atom score bounds every compatible
finite positive spectrum. Upper-node compatibility is checked by the completion theorem. -/
theorem lower_on_every_completion (d w₀ w₁ q : F) (w k : I → F)
    (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, 1/200 ≤ k i) (hq : 0 < q)
    (matchMoments : twoAtoms w₀ w₁ q = moments w k) :
    d-200*w₀-w₁/q ≤ exactScore d w k := by
  rw [← two_atoms_exact _ _ _ _ hq.ne', matchMoments]
  exact trial_lower _ _ _ hw hk _

/-- The centered inequalities needed by the two-atom construction follow from the
original finite nonnegative modal weights and the registered spectral interval. -/
theorem centered_constraints (w r : I → F) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (cap : ∀ i, r i ≤ 73/100-1/200) :
    0 ≤ ∑ i, w i ∧ 0 ≤ ∑ i, w i*r i ∧ 0 ≤ ∑ i, w i*r i^2 ∧
    (∑ i, w i*r i)^2 ≤ (∑ i, w i)*(∑ i, w i*r i^2) ∧
    (∑ i, w i*r i^2) ≤ (73/100-1/200)*(∑ i, w i*r i) := by
  refine ⟨Finset.sum_nonneg fun i _ => hw i,
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hr i),
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _), ?_, ?_⟩
  · apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg (r i)))
    intro i _
    exact le_of_eq (by ring)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (mul_nonneg (hw i) (hr i)) (sub_nonneg.mpr (cap i))]

/-- The endpoint spectral node a=1/200 plus the centered offsets yields these raw moments. -/
theorem raw_from_offsets (w r : I → F) :
    moments w (fun i => 1/200+r i) =
      ⟨∑ i, w i, (∑ i, w i)*(1/200)+∑ i, w i*r i,
        (∑ i, w i)*(1/200)^2+2*(1/200)*(∑ i, w i*r i)+∑ i, w i*r i^2⟩ := by
  apply Moments.ext
  · rfl
  · change (∑ i, w i*(1/200+r i)) = (∑ i, w i)*(1/200)+(∑ i, w i*r i)
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · change (∑ i, w i*(1/200+r i)^2) =
      (∑ i, w i)*(1/200)^2+2*(1/200)*(∑ i, w i*r i)+(∑ i, w i*r i^2)
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Every finite spectrum with the registered lower and upper bounds admits a two-atom
completion of its measured moments that attains the stated lower certificate. This
includes an empty or floor-only spectrum. -/
theorem attainable_completion (d : F) (w k : I → F) (hw : ∀ i, 0 ≤ w i)
    (hlo : ∀ i, 1/200 ≤ k i) (hhi : ∀ i, k i ≤ 73/100) :
    ∃ w₀ w₁ q : F, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 1/200 ≤ q ∧ q ≤ 73/100 ∧
      twoAtoms w₀ w₁ q = moments w k ∧
      trial d (moments w k) (1/q) = d-200*w₀-w₁/q := by
  let r (i : I) := k i-1/200
  let m := ∑ i, w i
  let u := ∑ i, w i*r i
  let v := ∑ i, w i*r i^2
  obtain ⟨hm, hu, hv, variance, cap⟩ := centered_constraints w r hw
    (fun i => sub_nonneg.mpr (hlo i)) (fun i => by dsimp [r]; linarith [hhi i])
  change 0 ≤ m at hm
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  change u^2 ≤ m*v at variance
  change v ≤ (73/100-1/200)*u at cap
  have raw : moments w k = ⟨m, m*(1/200)+u, m*(1/200)^2+2*(1/200)*u+v⟩ := by
    have he : (fun i => 1/200+r i) = k := by funext i; dsimp [r]; ring
    rw [← raw_from_offsets w r, he]
  rcases eq_or_lt_of_le hu with zero | pos
  · have uz : u = 0 := zero.symm
    have vz : v = 0 := by rw [uz, mul_zero] at cap; exact le_antisymm cap hv
    have hmom : twoAtoms m 0 (1/200) = moments w k := by
      rw [raw, uz, vz]
      simp [twoAtoms]
    refine ⟨m, 0, 1/200, hm, le_rfl, le_rfl, by norm_num, hmom, ?_⟩
    rw [← hmom]
    exact two_atoms_exact _ _ _ _ (by norm_num)
  · have vp : 0 < v := by
      by_contra! hn
      have bad := variance.trans (mul_nonpos_of_nonneg_of_nonpos hm hn)
      exact (sq_pos_of_pos pos).not_ge bad
    obtain ⟨w₀, w₁, q, h₀, h₁, hq, hq', hmom, attained⟩ :=
      two_atom_completion d m u v pos vp variance cap
    have equal := hmom.trans raw.symm
    exact ⟨w₀, w₁, q, h₀, h₁, hq.le, hq', equal, equal ▸ attained⟩

/-- The reciprocal-node response dominates every scalar trial on its two-atom moment fibre. -/
theorem two_atoms_optimal (d w₀ w₁ q z : F) (hw : 0 ≤ w₁) (hq : 1/200 ≤ q) :
    trial d (twoAtoms w₀ w₁ q) z ≤ trial d (twoAtoms w₀ w₁ q) (1/q) := by
  have pos : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hgap : trial d (twoAtoms w₀ w₁ q) (1/q)-trial d (twoAtoms w₀ w₁ q) z =
      w₁*(200-1/q)*(1-q*z)^2 := by
    unfold trial twoAtoms Moments.p Moments.h
    field_simp [pos.ne']
    ring
  have hinv : 1/q ≤ 200 := (div_le_iff₀ pos).mpr (by linarith)
  exact sub_nonneg.mp (hgap ▸ mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hinv)) (sq_nonneg _))

/-- With only the three directional moments, the best scalar trial is exactly the smallest
Schur score of a compatible spectral measure on [1/200,73/100]. The witness consists of
two nonnegative masses. Competitors may use a different finite number of modes. -/
theorem sharp_directional_bound {J : Type*} [Fintype J] (d : F) (w k : I → F)
    (hw : ∀ i, 0 ≤ w i) (hlo : ∀ i, 1/200 ≤ k i) (hhi : ∀ i, k i ≤ 73/100) :
    ∃ w₀ w₁ q : F, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 1/200 ≤ q ∧ q ≤ 73/100 ∧
      twoAtoms w₀ w₁ q = moments w k ∧
      trial d (moments w k) (1/q) = d-200*w₀-w₁/q ∧
      (∀ z, trial d (moments w k) z ≤ trial d (moments w k) (1/q)) ∧
      ∀ w' k' : J → F, (∀ j, 0 ≤ w' j) → (∀ j, 1/200 ≤ k' j) →
        moments w' k' = moments w k → trial d (moments w k) (1/q) ≤ exactScore d w' k' := by
  obtain ⟨w₀, w₁, q, h₀, h₁, hq, hb, matchRaw, attained⟩ :=
    attainable_completion d w k hw hlo hhi
  refine ⟨w₀, w₁, q, h₀, h₁, hq, hb, matchRaw, attained, ?_, ?_⟩
  · intro z
    rw [← matchRaw]
    exact two_atoms_optimal _ _ _ _ _ h₁ hq
  · intro w' k' hw' hk' same
    rw [← same]
    exact trial_lower _ _ _ hw' hk' _

/-- Nonzero directional mass at the floor gives zero curvature and zero linear term. -/
theorem occupied_singular (d z : F) :
    0 < (twoAtoms (1/400 : F) 0 (1/200)).mass ∧
    (twoAtoms (1/400 : F) 0 (1/200)).p = 0 ∧ (twoAtoms (1/400 : F) 0 (1/200)).h = 0 ∧
    trial d (twoAtoms (1/400) 0 (1/200)) z = d-1/2 := by
  norm_num [twoAtoms, trial, Moments.p, Moments.h]

/-- As either occupied mass w decreases toward zero, the two response coefficients stay
different, though at zero their moment data agree exactly. -/
theorem coefficient_paths (w : F) (hw : 0 < w) :
    (twoAtoms 0 w (1/5)).p/(twoAtoms 0 w (1/5)).h = 5 ∧
    (twoAtoms 0 w (1/2)).p/(twoAtoms 0 w (1/2)).h = 2 ∧
    twoAtoms (0 : F) 0 (1/5) = twoAtoms 0 0 (1/2) := by
  have path (q : F) (hq : 1/200 < q) :
      (twoAtoms 0 w q).p/(twoAtoms 0 w q).h = 1/q := by
    have pos : 0 < q := lt_trans (by norm_num) hq
    have nonzero : 200*q-1 ≠ 0 := by linarith
    have hp : (twoAtoms 0 w q).p = w*(200*q-1) := by unfold twoAtoms Moments.p; ring
    have hh : (twoAtoms 0 w q).h = w*q*(200*q-1) := by unfold twoAtoms Moments.h; ring
    rw [hp, hh]
    field_simp [hw.ne', pos.ne', nonzero]
  refine ⟨?_, ?_, ?_⟩
  · rw [path _ (by norm_num)]
    norm_num
  · rw [path _ (by norm_num)]
    norm_num
  · simp [twoAtoms]

end Direction

namespace Pair

def dot (u v : F × F) : F := u.1*v.1+u.2*v.2

def measured (s : F) : Direction.Moments F :=
  ⟨dot coupling coupling, dot coupling (action s coupling), dot (action s coupling) (action s coupling)⟩

theorem measured_scores (s : F) :
    (measured s).p = 1/20 ∧ (measured s).h = 41/4000 ∧
    Direction.trial (1/20) (measured s) (7/4) = -19609/64000 ∧
    Direction.trial (1/20) (measured s) ((measured s).p/(measured s).h) = -169/820 := by
  norm_num [measured, dot, action, coupling, Direction.trial, Direction.Moments.p,
    Direction.Moments.h]

/-- For this actual pair of registered vectors the lower spectral floor forces s≥low.
The optimal scalar response realizes exactly the least Schur value among these completions. -/
theorem sharp_pair_completion {s : F}
    (floored : ∀ u v, (1/200)*(u^2+v^2) ≤ eliminated s u v) :
    low ≤ s ∧ Direction.trial (1/20) (measured s) ((measured s).p/(measured s).h) ≤
      schur (21/200) (1/10) s (1/20) (1/20) := by
  have htest := floored (-1) 1
  unfold eliminated form at htest
  have hs : low ≤ s := by unfold low; linarith only [htest]
  refine ⟨hs, ?_⟩
  have lowBound := (opposite_schur (F := F)).1
  rw [(measured_scores s).2.2.2, ← lowBound]
  have dl : 0 < (21/200)*(low : F)-(1/10)^2 := by norm_num [low]
  have ds : 0 < (21/200)*s-(1/10)^2 := by unfold low at hs; linarith only [hs]
  apply sub_nonneg.mp
  rw [schur_difference _ _ _ _ _ _ dl.ne' ds.ne']
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr hs))
    (mul_nonneg dl.le ds.le)

end Pair

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complete

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.positive_form_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_form_iff

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.schur_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schur_difference

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Pair.same_observations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.same_observations

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Pair.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.admissible

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Pair.opposite_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.opposite_schur

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Pair.opposite_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.opposite_physical

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Pair.no_exact_classifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.no_exact_classifier

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Direction.residual_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direction.residual_gap

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Direction.trial_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direction.trial_lower

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Direction.optimal_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direction.optimal_gap

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Direction.zero_curvature_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direction.zero_curvature_exact

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Direction.two_atom_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direction.two_atom_completion

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Direction.attainable_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direction.attainable_completion

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Direction.sharp_directional_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direction.sharp_directional_bound

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Direction.occupied_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direction.occupied_singular

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Direction.coefficient_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Direction.coefficient_paths

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Pair.measured_scores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.measured_scores

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability.Pair.sharp_pair_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pair.sharp_pair_completion


end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.Identifiability
