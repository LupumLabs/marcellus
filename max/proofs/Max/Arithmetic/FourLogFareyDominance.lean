import Max.Arithmetic.FareyAncestry
import Max.Arithmetic.FourLogFareyLift

/-!. Outside the coordinate crossings a parent dominates its
children in the same signed order, even for vanishing weights. -/

namespace Max.Arithmetic.Farey

open FourLogProjection FourLogDescent FourLogProducer FourLogMinors
open FourLogWidth FourLogReplay

set_option autoImplicit false

/-- The first value lies on the segment from zero to the second. -/
private def Along (a b : ℤ) : Prop := 0 ≤ a * b ∧ a.natAbs ≤ b.natAbs

private lemma Along.refl (a : ℤ) : Along a a := ⟨mul_self_nonneg _, le_rfl⟩

private lemma Along.mul {a b d e : ℤ} (hab : Along a b) (hde : Along d e) :
    Along (a * d) (b * e) := by
  constructor
  · rw [mul_mul_mul_comm]
    exact mul_nonneg hab.1 hde.1
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul hab.2 hde.2

private lemma Along.add {a b : ℤ} (h : 0 ≤ a * b) : Along a (a + b) := by
  constructor
  · rw [mul_add]
    exact add_nonneg (mul_self_nonneg _) h
  · rcases mul_nonneg_iff.mp h with h | h <;> omega

private lemma Along.fits {a b : ℤ} (h : Along a b) (hb : fits b) : fits a := by
  obtain ⟨hs, ha⟩ := h
  unfold FourLogWidth.fits at *
  rcases mul_nonneg_iff.mp hs with h | h <;> omega

variable {p n : Node} {c m : Vector4} {l : Lift} {h : Fin 4 → ℕ} {t w : Terms}

private lemma cost_le {u v : Vector4} (hu : ∀ i, Along (u i) (v i)) :
    cost h u ≤ cost h v := by
  have le (i) : (u i).natAbs * h i ≤ (v i).natAbs * h i := Nat.mul_le_mul_right _ (hu i).2
  exact Nat.add_le_add (Nat.add_le_add (le 0) (le 1)) (Nat.add_le_add (le 2) (le 3))

/-- Products follow the signed segments. The ordered differences are exact. -/
private structure Bounds (t w : Terms) : Prop where
  x : Along t.x w.x
  y : Along t.y w.y
  u : ∀ i, Along (t.u i) (w.u i)
  v : ∀ i, Along (t.v i) (w.v i)
  det : ∀ i j, minor t.u t.v i j = minor w.u w.v i j

private lemma Bounds.ready (hw : Bounds t w) (hr : Ready h w) : Ready h t := by
  obtain ⟨⟨hx, hy, hu, hv⟩, ⟨ha, hb, hl, hr, hc, hd⟩⟩ := hr
  refine ⟨⟨hw.x.fits hx, hw.y.fits hy, fun i => (hw.u i).fits (hu i),
    fun i => (hw.v i).fits (hv i)⟩, ⟨(cost_le hw.u).trans_lt ha, (cost_le hw.v).trans_lt hb,
    fun i => (hw.x.mul (hw.u i)).fits (hl i), fun i => (hw.y.mul (hw.v i)).fits (hr i),
    fun i j ne => ((hw.u i).mul (hw.v j)).fits (hc i j ne), ?_⟩⟩
  intro i j hij
  rw [hw.det]
  exact hd i j hij

private lemma signed_column {a b d e : ℤ}
    (hs : ∀ i, Along (combine c m a b i) (combine c m d e i)) (x : ℤ) (i : Fin 4) :
    Along (combine c m (x * a) (x * b) i) (combine c m (x * d) (x * e) i) := by
  simp only [combine, mul_assoc, ← mul_add]
  exact (Along.refl x).mul (hs i)

private lemma lift_bounds (hp : p.Adj) (hn : n.Adj) (hb : p.b ≤ n.b) (he : p.e ≤ n.e)
    (hu : ∀ i, Along (combine c m p.a p.b i) (combine c m n.a n.b i))
    (hv : ∀ i, Along (combine c m p.d p.e i) (combine c m n.d n.e i)) :
    Bounds (p.terms c m l) (n.terms c m l) := by
  have pos {a b : ℤ} (ha : 0 < a) (le : a ≤ b) : Along a b :=
    ⟨mul_nonneg ha.le (ha.le.trans le), by omega⟩
  have hy := pos hp.1 hb
  have hx : Along (-p.e) (-n.e) := by
    simpa only [neg_one_mul] using (Along.refl (-1)).mul (pos hp.2.1 he)
  have det (i j) : minor (p.terms c m l).u (p.terms c m l).v i j =
      minor (n.terms c m l).u (n.terms c m l).v i j := by
    rw [Node.minor_terms, Node.minor_terms, hp.2.2, hn.2.2]
  cases hs : l.swap <;> simp only [Node.terms, hs, Bool.false_eq_true, ↓reduceIte] at det ⊢
  · exact ⟨(Along.refl _).mul hx, (Along.refl _).mul hy,
      signed_column hu _, signed_column hv _, det⟩
  · exact ⟨(Along.refl _).mul hy, (Along.refl _).mul hx,
      signed_column hv _, signed_column hu _, det⟩

private lemma parent_bounds (hp : p.Adj) (hn : n.Adj) (child : n = p.left ∨ n = p.right)
    (free : ¬ ∃ i, p.crosses (c i) (m i)) :
    p.b ≤ n.b ∧ p.e ≤ n.e ∧ Bounds (p.terms c m l) (n.terms c m l) := by
  have agree (i) : 0 ≤ combine c m p.a p.b i * combine c m p.d p.e i :=
    le_of_not_gt fun h => free ⟨i, h⟩
  have med (i) : combine c m (p.a + p.d) (p.b + p.e) i =
      combine c m p.a p.b i + combine c m p.d p.e i := by
    simp only [combine]
    ring
  rcases child with rfl | rfl
  · have le : p.e ≤ p.b + p.e := le_add_of_nonneg_left hp.1.le
    refine ⟨le_rfl, le, lift_bounds hp hn le_rfl le (fun _ => .refl _) ?_⟩
    intro i
    dsimp only [Node.left]
    rw [med, add_comm]
    exact Along.add (by rw [mul_comm]; exact agree i)
  · have le : p.b ≤ p.b + p.e := le_add_of_nonneg_right hp.2.1.le
    refine ⟨le, le_rfl, lift_bounds hp hn le le_rfl ?_ (fun _ => .refl _)⟩
    intro i
    dsimp only [Node.right]
    rw [med]
    exact Along.add (agree i)

private lemma ascend {P : ∀ n : Node, n.Adj → Prop} (n : Node) (hn : n.Adj)
    (strip : ∀ k hk, P (Node.strip k) hk)
    (step : ∀ p n : Node, ∀ hp hn, (n = p.left ∨ n = p.right) → P p hp → P n hn) : P n hn :=
  hn.inductionOn (P := fun z => ∀ hz, P z hz) strip
    (fun p hp ih hz => step p p.left hp hz (.inl rfl) (ih hp))
    (fun p hp ih hz => step p p.right hp hz (.inr rfl) (ih hp)) hn

/-- Keep both children of every crossing, including zero-weight rows.
Elsewhere pass to the parent with the very same signs and order. -/
theorem dominate_components (hn : n.Adj) (hr : Ready h (n.terms c m l)) :
    ∃ v : Node, v.Adj ∧ v.Representative c m ∧ Ready h (v.terms c m l) ∧
      v.b ≤ n.b ∧ v.e ≤ n.e ∧
      (v.terms c m l).x.natAbs ≤ (n.terms c m l).x.natAbs ∧
      (v.terms c m l).y.natAbs ≤ (n.terms c m l).y.natAbs ∧
      cost h (v.terms c m l).u ≤ cost h (n.terms c m l).u ∧
      cost h (v.terms c m l).v ≤ cost h (n.terms c m l).v := by
  induction n, hn using ascend with
  | strip k hk =>
    exact ⟨_, hk, .inl ⟨k, rfl⟩, hr, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | step p n hp hn child ih =>
    by_cases hit : ∃ i, p.crosses (c i) (m i)
    · exact ⟨n, hn, .inr ⟨p, hp, hit, child⟩, hr,
        le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    obtain ⟨hb, he, hs⟩ := parent_bounds (l := l) hp hn child hit
    obtain ⟨v, hv, rep, ready, b, e, x, y, u, w⟩ := ih (hs.ready hr)
    exact ⟨v, hv, rep, ready, b.trans hb, e.trans he, x.trans hs.x.2, y.trans hs.y.2,
      u.trans (cost_le hs.u), w.trans (cost_le hs.v)⟩

theorem dominate (hn : n.Adj) (hr : Ready h (n.terms c m l)) :
    ∃ v : Node, v.Adj ∧ v.Representative c m ∧ Ready h (v.terms c m l) ∧
      v.b ≤ n.b ∧ v.e ≤ n.e ∧ (v.terms c m l).product h ≤ (n.terms c m l).product h := by
  obtain ⟨v, hv, rep, ready, b, e, _, _, u, w⟩ := dominate_components hn hr
  exact ⟨v, hv, rep, ready, b, e, Nat.mul_le_mul u w⟩

end Max.Arithmetic.Farey
