import Max.Hypotheses.PolyMax.Offplane.Three.Line
import Max.Hypotheses.PolyMax.Offplane.Three.Fibre.Card

/-!
# The points of a planar region sent to one point, counted by the frontier on a line

An open set K of the plane with compact closure and a map F of the plane
that is continuous on the closure of K and agrees near each point of K
with a homeomorphism. Fix a point P, a vector n ≠ 0 and a set Y. Suppose
that the position of F along the line through P across n is injective on
the fibre (`Line.fibre`) near each point of Y, and that every other point
of the frontier of K that F sends into the line beyond P is isolated in
the fibre.

`Line.card_le`: then K has at most as many points sent to P as Y has
points of the fibre beyond P. `Line.card_le'`: the same with the
positions short of P.

Proof. This is `Fibre.card_le` for the fibre, with the points of K on the
line as the regular part: the inverse of the local homeomorphism along
the line is the section, and the other points of the fibre lie on the
frontier as K is open. The second statement is the first for -n.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Line

open Set Filter Topology

set_option autoImplicit false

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

/-- Through a point of K on the line a section of the position rises in the fibre. -/
private lemma rises {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {n P : ℝ × ℝ} (opn : IsOpen K)
    (loc : ∀ z ∈ K, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      z ∈ φ.source ∧ EqOn φ F φ.source) (hn : n ≠ 0) {z : ℝ × ℝ} (zK : z ∈ K)
    (zA : dot n (F z) = dot n P) :
    Fibre.Rises (fibre K F n P) (fun z => dot (turn n) (F z)) z := by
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

/-- Let K be an open set of the plane with compact closure and F a map that is continuous on
the closure of K and agrees near each point of K with a homeomorphism. Let n ≠ 0. Let the
position of F along the line through P across n be injective, near each point of a set Y, on
the points of the closure of K that F sends into that line, and let every other point of the
frontier of K that F sends into the line at a position beyond that of P be isolated among
those points. Then K has at most as many points sent to P as Y has such points beyond P. -/
theorem card_le {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {n P : ℝ × ℝ} {Y : Set (ℝ × ℝ)}
    (opn : IsOpen K) (compact : IsCompact (closure K))
    (cont : ContinuousOn F (closure K))
    (loc : ∀ z ∈ K, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      z ∈ φ.source ∧ EqOn φ F φ.source) (hn : n ≠ 0)
    (injY : ∀ y ∈ Y, ∃ W ∈ 𝓝[fibre K F n P] y, InjOn (fun z => dot (turn n) (F z)) W)
    (iso : ∀ z ∈ frontier K, dot n (F z) = dot n P →
      dot (turn n) P < dot (turn n) (F z) → z ∉ Y → ∃ W ∈ 𝓝 z, W ∩ fibre K F n P ⊆ {z}) :
    {z | z ∈ K ∧ F z = P}.encard ≤
      {y | y ∈ Y ∧ y ∈ fibre K F n P ∧ dot (turn n) P < dot (turn n) (F y)}.encard := by
  have cA : ContinuousOn (fun z => dot n (F z)) (closure K) :=
    (continuous_dot n).comp_continuousOn cont
  have cB : ContinuousOn (fun z => dot (turn n) (F z)) (closure K) :=
    (continuous_dot (turn n)).comp_continuousOn cont
  have cX : IsCompact (fibre K F n P) :=
    compact.of_isClosed_subset
      (cA.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left
  have key := Fibre.card_le (X := fibre K F n P)
    (O := K ∩ {z | dot n (F z) = dot n P}) (f := fun z => dot (turn n) (F z))
    (p := dot (turn n) P) (Y := Y) cX (cB.mono inter_subset_left)
    (fun z hz => ⟨subset_closure hz.1,hz.2⟩)
    (fun z hz _ => rises opn loc hn hz.1 hz.2)
    (fun z hz _ => injOn_nhds loc hn hz.1) injY ?_
  · refine le_trans (encard_le_encard ?_) key
    rintro z ⟨zK,zP⟩
    exact ⟨⟨zK,by rw [mem_setOf_eq,zP]⟩,by rw [zP]⟩
  · -- the other points of the fibre are on the frontier
    rintro z ⟨zc,zA⟩ zO lt zY
    refine iso z ?_ zA lt zY
    rw [opn.frontier_eq]
    exact ⟨zc,fun zK => zO ⟨zK,zA⟩⟩

/-- Let K be an open set of the plane with compact closure and F a map that is continuous on
the closure of K and agrees near each point of K with a homeomorphism. Let n ≠ 0. Let the
position of F along the line through P across n be injective, near each point of a set Y, on
the points of the closure of K that F sends into that line, and let every other point of the
frontier of K that F sends into the line at a position short of that of P be isolated among
those points. Then K has at most as many points sent to P as Y has such points short of P. -/
theorem card_le' {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {n P : ℝ × ℝ} {Y : Set (ℝ × ℝ)}
    (opn : IsOpen K) (compact : IsCompact (closure K))
    (cont : ContinuousOn F (closure K))
    (loc : ∀ z ∈ K, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      z ∈ φ.source ∧ EqOn φ F φ.source) (hn : n ≠ 0)
    (injY : ∀ y ∈ Y, ∃ W ∈ 𝓝[fibre K F n P] y, InjOn (fun z => dot (turn n) (F z)) W)
    (iso : ∀ z ∈ frontier K, dot n (F z) = dot n P →
      dot (turn n) (F z) < dot (turn n) P → z ∉ Y → ∃ W ∈ 𝓝 z, W ∩ fibre K F n P ⊆ {z}) :
    {z | z ∈ K ∧ F z = P}.encard ≤
      {y | y ∈ Y ∧ y ∈ fibre K F n P ∧ dot (turn n) (F y) < dot (turn n) P}.encard := by
  have key := card_le (n := -n) (P := P) (Y := Y) opn compact cont loc (neg_ne_zero.mpr hn) ?_ ?_
  · refine key.trans (encard_le_encard ?_)
    rintro y ⟨yY,yX,lt⟩
    rw [fibre_neg] at yX
    rw [turn_neg,dot_neg,dot_neg,neg_lt_neg_iff] at lt
    exact ⟨yY,yX,lt⟩
  · intro y yY
    rw [fibre_neg]
    obtain ⟨W,hW,inj⟩ := injY y yY
    refine ⟨W,hW,fun a ha b hb e => inj ha hb ?_⟩
    simp only [turn_neg,dot_neg,neg_inj] at e
    exact e
  · intro z hz zA lt zY
    rw [fibre_neg]
    rw [dot_neg,dot_neg,neg_inj] at zA
    rw [turn_neg,dot_neg,dot_neg,neg_lt_neg_iff] at lt
    exact iso z hz zA lt zY

end Max.Hypotheses.PolyMax.Offplane.Line
