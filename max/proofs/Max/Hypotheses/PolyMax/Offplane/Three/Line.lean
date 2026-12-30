import Max.Hypotheses.PolyMax.Offplane.Three.Fibre
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The points of a planar region that a map sends to one point, counted along a line

An open set K of the plane with compact closure and a map F of the plane
that is continuous on the closure of K and agrees near each point of K
with a homeomorphism. Fix a point P and a vector n ≠ 0. The line through
P across n is the set of v with `dot n v = dot n P`, and
`dot (turn n) v` is the position of v along it. `Line.fibre` is the set
of points of the closure of K that F sends into that line.

`Line.subsingleton`: suppose that the position of F is injective on the
fibre near a point y, and that every other point of the frontier of K
that F sends into the line beyond P is isolated in the fibre. Then at
most one point of K is sent to P.

This is `Fibre.subsingleton` for the fibre, with the points of K as the
regular part: the inverse of the local homeomorphism along the line is
the section.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Line

open Set Filter Topology

set_option autoImplicit false

/-- The product n.1 v.1 + n.2 v.2. -/
def dot (n v : ℝ × ℝ) : ℝ :=
  n.1 * v.1 + n.2 * v.2

/-- The quarter turn (−n.2, n.1) of n. -/
def turn (n : ℝ × ℝ) : ℝ × ℝ :=
  (-n.2, n.1)

/-- The points of the closure of K that F sends into the line through P across n. -/
def fibre (K : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) (n P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  closure K ∩ {z | dot n (F z) = dot n P}

/-- The product with a fixed vector is continuous. -/
theorem continuous_dot (n : ℝ × ℝ) : Continuous (dot n) := by
  unfold dot
  fun_prop

/-- The product with n as a continuous linear map. -/
noncomputable def dotL (n : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  n.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + n.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The value of `dotL`. -/
theorem dotL_apply (n v : ℝ × ℝ) : dotL n v = dot n v := by
  simp [dotL,dot]

/-- The product with the opposite vector. -/
theorem dot_neg (n v : ℝ × ℝ) : dot (-n) v = -dot n v := by
  simp only [dot,Prod.fst_neg,Prod.snd_neg]
  ring

/-- The quarter turn of the opposite vector. -/
theorem turn_neg (n : ℝ × ℝ) : turn (-n) = -turn n := by
  simp [turn]

/-- The opposite vector gives the same line. -/
theorem fibre_neg (K : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) (n P : ℝ × ℝ) :
    fibre K F (-n) P = fibre K F n P := by
  ext z
  simp only [fibre,mem_inter_iff,mem_setOf_eq,dot_neg,neg_inj]

/-- The squared length of a vector that is not zero is positive. -/

theorem norm_pos {n : ℝ × ℝ} (hn : n ≠ 0) : 0 < n.1 ^ 2 + n.2 ^ 2 := by
  have h : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
    by_contra h
    rcases not_or.mp h with ⟨h1,h2⟩
    exact hn (Prod.ext (not_not.mp h1) (not_not.mp h2))
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

/-- Two vectors with equal products with n ≠ 0 and with its quarter turn are equal. -/
theorem ext {n v w : ℝ × ℝ} (hn : n ≠ 0) (h1 : dot n v = dot n w)
    (h2 : dot (turn n) v = dot (turn n) w) : v = w := by
  have N := norm_pos hn
  simp only [dot,turn] at h1 h2
  refine Prod.ext ?_ ?_
  · have h : (n.1 ^ 2 + n.2 ^ 2) * (v.1 - w.1) = 0 := by
      linear_combination n.1 * h1 - n.2 * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left N.ne')
  · have h : (n.1 ^ 2 + n.2 ^ 2) * (v.2 - w.2) = 0 := by
      linear_combination n.2 * h1 + n.1 * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left N.ne')

/-- The point of the line through P across n at position t. -/
private noncomputable def at' (n P : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (P.1 + (t - dot (turn n) P) / (n.1 ^ 2 + n.2 ^ 2) * -n.2,
    P.2 + (t - dot (turn n) P) / (n.1 ^ 2 + n.2 ^ 2) * n.1)

private lemma dot_at (n P : ℝ × ℝ) (t : ℝ) : dot n (at' n P t) = dot n P := by
  unfold dot at'
  ring

private lemma turn_at {n : ℝ × ℝ} (hn : n ≠ 0) (P : ℝ × ℝ) (t : ℝ) :
    dot (turn n) (at' n P t) = t := by
  have N := (norm_pos hn).ne'
  simp only [dot,at',turn]
  field_simp
  ring

private lemma continuous_at' (n P : ℝ × ℝ) : Continuous (at' n P) := by
  unfold at'
  fun_prop

variable {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {n P y : ℝ × ℝ}

/-- Near a point of K the position along the line is injective on the fibre. -/
theorem injOn_nhds
    (loc : ∀ z ∈ K, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      z ∈ φ.source ∧ EqOn φ F φ.source) (hn : n ≠ 0) {z : ℝ × ℝ} (zK : z ∈ K) :
    ∃ W ∈ 𝓝[fibre K F n P] z, InjOn (fun z => dot (turn n) (F z)) W := by
  obtain ⟨φ,zφ,eq⟩ := loc z zK
  refine ⟨φ.source ∩ fibre K F n P,
    inter_mem (mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds zφ)) self_mem_nhdsWithin,?_⟩
  rintro a ⟨aφ,-,aA⟩ b ⟨bφ,-,bA⟩ e
  have Fab : F a = F b := ext hn (aA.trans bA.symm) e
  rw [← eq aφ,← eq bφ] at Fab
  exact φ.injOn aφ bφ Fab

/-- Let K be an open set of the plane with compact closure and F a map that is continuous
on the closure of K and agrees near each point of K with a homeomorphism. Let n ≠ 0. If the
position of F along the line through P across n is injective, near y, on the points of the
closure of K that F sends into that line, and every other point of the frontier of K that F
sends into the line at a position beyond that of P is isolated among those points, then at
most one point of K is sent to P. -/
theorem subsingleton (opn : IsOpen K) (compact : IsCompact (closure K))
    (cont : ContinuousOn F (closure K))
    (loc : ∀ z ∈ K, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      z ∈ φ.source ∧ EqOn φ F φ.source) (hn : n ≠ 0)
    (injy : ∃ W ∈ 𝓝[fibre K F n P] y, InjOn (fun z => dot (turn n) (F z)) W)
    (iso : ∀ z ∈ frontier K, dot n (F z) = dot n P →
      dot (turn n) P < dot (turn n) (F z) → z ≠ y → ∃ W ∈ 𝓝 z, W ∩ fibre K F n P ⊆ {z}) :
    {z | z ∈ K ∧ F z = P}.Subsingleton := by
  have cA : ContinuousOn (fun z => dot n (F z)) (closure K) :=
    (continuous_dot n).comp_continuousOn cont
  have cB : ContinuousOn (fun z => dot (turn n) (F z)) (closure K) :=
    (continuous_dot (turn n)).comp_continuousOn cont
  have cX : IsCompact (fibre K F n P) :=
    compact.of_isClosed_subset
      (cA.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left
  have key := Fibre.subsingleton (X := fibre K F n P)
    (O := K ∩ {z | dot n (F z) = dot n P}) (f := fun z => dot (turn n) (F z))
    (p := dot (turn n) P) (y := y) cX (cB.mono inter_subset_left)
    (fun z hz => ⟨subset_closure hz.1,hz.2⟩) ?_ ?_ injy ?_
  · intro a ⟨aK,aP⟩ b ⟨bK,bP⟩
    exact key ⟨⟨aK,by rw [mem_setOf_eq,aP]⟩,by rw [aP]⟩ ⟨⟨bK,by rw [mem_setOf_eq,bP]⟩,by rw [bP]⟩
  · -- the section through a point of K
    rintro z ⟨zK,zA⟩ -
    obtain ⟨φ,zφ,eq⟩ := loc z zK
    have start : at' n P (dot (turn n) (F z)) = F z :=
      ext hn ((dot_at n P _).trans zA.symm) (turn_at hn P _)
    have Fz : F z ∈ φ.target := by
      rw [← eq zφ]
      exact φ.map_source zφ
    have back : φ.symm (F z) = z := by
      rw [← eq zφ]
      exact φ.left_inv zφ
    have near : ∀ᶠ t in 𝓝 (dot (turn n) (F z)),
        at' n P t ∈ φ.target ∧ φ.symm (at' n P t) ∈ K := by
      have c := (continuous_at' n P).continuousAt (x := dot (turn n) (F z))
      have c2 : ContinuousAt (fun t => φ.symm (at' n P t)) (dot (turn n) (F z)) :=
        ContinuousAt.comp (g := φ.symm) (by rw [start]; exact φ.continuousAt_symm Fz) c
      have v : φ.symm (at' n P (dot (turn n) (F z))) = z := by rw [start,back]
      have e1 : ∀ᶠ t in 𝓝 (dot (turn n) (F z)), at' n P t ∈ φ.target :=
        c.eventually (by rw [start]; exact φ.open_target.mem_nhds Fz)
      have e2 : ∀ᶠ t in 𝓝 (dot (turn n) (F z)), φ.symm (at' n P t) ∈ K :=
        c2.eventually (by
          show K ∈ 𝓝 (φ.symm (at' n P (dot (turn n) (F z))))
          rw [v]
          exact opn.mem_nhds zK)
      exact e1.and e2
    obtain ⟨r,r0,hr⟩ := Metric.eventually_nhds_iff.mp near
    have inside : ∀ t ∈ Icc (dot (turn n) (F z)) (dot (turn n) (F z) + r / 2),
        at' n P t ∈ φ.target ∧ φ.symm (at' n P t) ∈ K := fun t ht =>
      hr (by
        rw [Real.dist_eq,abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2])
    refine ⟨r / 2,half_pos r0,fun t => φ.symm (at' n P t),?_,?_,?_⟩
    · intro t ht
      exact ((φ.continuousAt_symm (inside t ht).1).comp
        (continuous_at' n P).continuousAt).continuousWithinAt
    · show φ.symm (at' n P (dot (turn n) (F z))) = z
      rw [start,back]
    · intro t ht
      have im : F (φ.symm (at' n P t)) = at' n P t := by
        rw [← eq (φ.map_target (inside t ht).1)]
        exact φ.right_inv (inside t ht).1
      refine ⟨⟨subset_closure (inside t ht).2,?_⟩,?_⟩
      · rw [mem_setOf_eq,im]
        exact dot_at n P t
      · show dot (turn n) (F (φ.symm (at' n P t))) = t
        rw [im]
        exact turn_at hn P t
  · -- the position is injective near a point of K
    rintro z ⟨zK,-⟩ -
    exact injOn_nhds loc hn zK
  · -- the other points of the fibre are on the frontier
    rintro z ⟨zc,zA⟩ zO lt zy
    refine iso z ?_ zA lt zy
    rw [opn.frontier_eq]
    exact ⟨zc,fun zK => zO ⟨zK,zA⟩⟩

/-- The same with the positions short of that of P in place of those beyond it. -/
theorem subsingleton' (opn : IsOpen K) (compact : IsCompact (closure K))
    (cont : ContinuousOn F (closure K))
    (loc : ∀ z ∈ K, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      z ∈ φ.source ∧ EqOn φ F φ.source) (hn : n ≠ 0)
    (injy : ∃ W ∈ 𝓝[fibre K F n P] y, InjOn (fun z => dot (turn n) (F z)) W)
    (iso : ∀ z ∈ frontier K, dot n (F z) = dot n P →
      dot (turn n) (F z) < dot (turn n) P → z ≠ y → ∃ W ∈ 𝓝 z, W ∩ fibre K F n P ⊆ {z}) :
    {z | z ∈ K ∧ F z = P}.Subsingleton := by
  refine subsingleton (n := -n) (y := y) opn compact cont loc (neg_ne_zero.mpr hn) ?_ ?_
  · rw [fibre_neg]
    obtain ⟨W,hW,inj⟩ := injy
    refine ⟨W,hW,fun a ha b hb e => inj ha hb ?_⟩
    simp only [turn_neg,dot_neg,neg_inj] at e
    exact e
  · intro z hz zA lt zy
    rw [fibre_neg]
    rw [dot_neg,dot_neg,neg_inj] at zA
    rw [turn_neg,dot_neg,dot_neg,neg_lt_neg_iff] at lt
    exact iso z hz zA lt zy

end Max.Hypotheses.PolyMax.Offplane.Line
