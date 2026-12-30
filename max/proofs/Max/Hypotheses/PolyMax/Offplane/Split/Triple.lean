import Max.Hypotheses.PolyMax.Offplane.Split.DiskCheck

/-! # One upper source and three upper maxima

Three rational disks with the same radius are checked separately for the
same physical potential. The signed labels must specify a horizontal marked
line and exactly one label above it. Disjointness ensures that the three
maxima are distinct. Heights of the other positive labels may be zero.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Triple

open Offplane.Split Chart Derivatives DiskCheck
open scoped RealInnerProductSpace

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Point} {q : Fin n → ℚ} {i l k : Fin n}
  {a : Fin 3 → Data n} {r : ℚ}

/-- Marked source hypotheses on the rational input. -/
def labels (p : Fin n → Point) (q : Fin n → ℚ) (i l k : Fin n) : Prop :=
  (∀ j m, p j = p m → j = m) ∧ i ≠ l ∧ q i < 0 ∧ q l < 0 ∧
  (∀ j, j ≠ i → j ≠ l → 0 < q j) ∧ (p i).2 = 0 ∧ (p l).2 = 0 ∧
  (∀ j, 0 < (p j).2 ↔ j = k)

/-- Common radius, disjoint disks and strictly positive heights. -/
def separated (a : Fin 3 → Data n) (r : ℚ) : Prop :=
  (∀ j, (a j).r = r) ∧
  (∀ j m, j ≠ m → (2*r)^2 < squared (a j).x (a m).x) ∧ (∀ j, r < (a j).x.2)

/-- A physical failure of the upper count with one positive label above the line. -/
structure Witness (p : Fin n → Space) (q : Fin n → ℝ) (i l k : Fin n)
    (v e : Space) : Prop where
  inj : Function.Injective p
  distinct : i ≠ l
  left : q i < 0
  right : q l < 0
  pos : ∀ j, j ≠ i → j ≠ l → 0 < q j
  unit : ‖v‖ = 1
  level : ∀ j, ⟪v,p j⟫ = 0
  tangent : ⟪v,e⟫ = 0
  wall : ⟪e,p l - p i⟫ = 0
  nonzero : e ≠ 0
  upper : ∀ j, 0 < ⟪e,p j - p i⟫ ↔ j = k
  peaks : ∃ X : Fin 3 → Space, Function.Injective X ∧
    ∀ j, 0 < ⟪e,X j - p i⟫ ∧ Peak.Maximum p q v 0 (X j)

noncomputable section

def e := embed (0,1)

theorem height (hi : (p i).2 = 0) (X : Space) : ⟪e,X - sites p i⟫ = X 1 := by
  rw [inner_sub_right]
  have up (u : Space) : ⟪e,u⟫ = u 1 := by
    simp [e,embed,PiLp.inner_apply,Fin.sum_univ_three]
  rw [up,up]
  simp [sites,embed,hi]

private theorem coordinate {X : Space} {x : Point}
    (h : dist X (embed x) < r) : |X 1 - (x.2 : ℝ)| < r := by
  refine lt_of_le_of_lt ?_ h
  rw [dist_eq_norm,← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,norm_sq]
  change (X 1 - (x.2 : ℝ)) ^ 2 ≤ _ + (X 1 - (x.2 : ℝ)) ^ 2 + _
  nlinarith [sq_nonneg ((X-embed x) 0),sq_nonneg ((X-embed x) 2)]

private theorem apart (sep : separated a r) (hr : 0 < r) {j m : Fin 3} (ne : j ≠ m) :
    2*(r : ℝ) < dist (embed (a j).x) (embed (a m).x) := by
  have gap : (2*(r : ℝ))^2 < (squared (a j).x (a m).x : ℝ) := by
    exact_mod_cast sep.2.1 j m ne
  have pos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← sq_lt_sq₀ (by positivity) dist_nonneg,dist_eq_norm,norm_sq]
  simpa [embed,squared] using gap

/-- Produce distinct physical maxima with both locations and side signs. -/
theorem three (hi : (p i).2 = 0) (sep : separated a r)
    (ok : ∀ j, valid p q (a j)) :
    ∃ X : Fin 3 → Space, Function.Injective X ∧ ∀ j,
      dist (X j) (embed (a j).x) < r ∧ 0 < ⟪e,X j - sites p i⟫ ∧
      Peak.Maximum (sites p) (charges q) normal 0 (X j) := by
  choose X close mx using fun j => (sound (ok j)).1
  have near (j) : dist (X j) (embed (a j).x) < r := by
    simpa only [sep.1] using close j
  refine ⟨X,?_,fun j => ⟨near j,?_,mx j⟩⟩
  · intro j m eq
    by_contra ne
    have hr : 0 < r := (ok j).1.trans_eq (sep.1 j)
    have hj := near j
    have h := dist_triangle (embed (a j).x) (X j) (embed (a m).x)
    rw [dist_comm (embed (a j).x) (X j),eq] at h
    rw [eq] at hj
    linarith only [apart sep hr ne,h,hj,near m]
  rw [height hi]
  have pos : (r : ℝ) < (a j).x.2 := by exact_mod_cast sep.2.2 j
  linarith only [pos,(abs_lt.mp (coordinate (near j))).1]

/-- The label and disk checks imply the geometric witness. -/
theorem soundness (hl : labels p q i l k) (sep : separated a r)
    (ok : ∀ j, valid p q (a j)) : Witness (sites p) (charges q) i l k normal e := by
  obtain ⟨mon,neq,neg,neg',pos,hi,hj,sg⟩ := hl
  obtain ⟨X,inj,all⟩ := three hi sep ok
  refine ⟨Chart.injective.comp (fun {_ _} => mon _ _),neq,?_,?_,?_,unit,
    fun j => flat (p j),flat _,?_,?_,?_,X,inj,fun j => (all j).2⟩
  · unfold charges
    exact_mod_cast neg
  · unfold charges
    exact_mod_cast neg'
  · intro j h1 h2
    unfold charges
    exact_mod_cast pos j h1 h2
  · rw [height hi]
    simp [sites,embed,hj]
  · intro eq
    have nz := congrArg (fun u : Space => u 1) eq
    norm_num [e,embed] at nz
  intro j
  rw [height hi]
  simpa [sites,embed] using sg j

variable {P : Fin n → Space} {Q : Fin n → ℝ} {v w : Space}

theorem Witness.only (h : Witness P Q i l k v w) :
    {j | 0 < Q j ∧ 0 < ⟪w,P j - P i⟫} = {k} := by
  ext j
  rw [Set.mem_setOf_eq,h.upper,Set.mem_singleton_iff]
  refine and_iff_right_of_imp fun eq => ?_
  have pos := (h.upper j).mpr eq
  exact h.pos j (by rintro rfl; simp at pos)
    (by rintro rfl; exact pos.ne' h.wall)

/-- The three points give a lower bound regardless of any further maxima. -/
theorem Witness.count (h : Witness P Q i l k v w) :
    3 ≤ {x | 0 < ⟪w,x - P i⟫ ∧ Peak.Maximum P Q v 0 x}.encard := by
  obtain ⟨X,inj,peaks⟩ := h.peaks
  have into : Set.MapsTo X Set.univ {x | 0 < ⟪w,x - P i⟫ ∧ Peak.Maximum P Q v 0 x} :=
    fun j _ => peaks j
  simpa [Set.encard_univ,ENat.card_eq_coe_fintype_card] using
    Set.encard_le_encard_of_injOn into inj.injOn

/-- The number of maxima on this side exceeds the positive label count plus one. -/
theorem Witness.excess (h : Witness P Q i l k v w) :
    {j | 0 < Q j ∧ 0 < ⟪w,P j - P i⟫}.encard + 1 <
      {x | 0 < ⟪w,x - P i⟫ ∧ Peak.Maximum P Q v 0 x}.encard := by
  rw [h.only,Set.encard_singleton]
  exact lt_of_lt_of_le (by norm_num) h.count

end
end Max.Hypotheses.PolyMax.Offplane.Split.Triple
