import Max.Hypotheses.PolyMax.Offplane.Three.Fibre
import Mathlib.Data.Set.Card

/-!
# Points of a fibre, at most as many as the points of Y above it

A compact set X of a metric space and a real function f, continuous on X.
A subset O of X is the regular part: through each of its points at level
at least p a continuous section of f runs to the right inside X
(`Fibre.Rises`), and f is injective on X near each such point. Near each
point of a set Y, f is injective on X, and every other point of X outside
O above the level p is isolated in X.

`Fibre.card_le`: then O has at most as many points at the level p as Y
has points of X above p.

Proof. If Y has infinitely many points in X above p there is nothing to
prove; else let Y' be these points. For t ≥ p let Φ t be the number of
points of O at level t plus the number of points of Y' at level at most
t. Just above t, the sections from finitely many points of O at level t
stay apart and in O: a section meets no point that is isolated in X, and
it misses the finitely many levels of Y'. Just below t, each point of X
at a level near t lies near a point of X at level t, by compactness; near
a point of O or of Y there is at most one, near an isolated point none.
So Φ does not drop just above t and is at least its values just below t,
and by a supremum it is at least Φ p from p up. Above the values of f on
X it counts only Y'.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Fibre

open Set Filter Topology

set_option autoImplicit false

section

variable {M : Type*} [MetricSpace M] {X O Y : Set M} {f : M → ℝ} {p : ℝ}

/-- The number of points of O at the level t plus that of points of Y in X above p up to t. -/
private noncomputable def tally (X O Y : Set M) (f : M → ℝ) (p t : ℝ) : ℕ∞ :=
  {x | x ∈ O ∧ f x = t}.encard + {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y ≤ t}.encard

/-- A section g of f inside X, continuous on [a, b], passes at no inner level s through a point
g s that a neighbourhood W isolates in X. -/
private lemma pass {g : ℝ → M} {a b s : ℝ} (gc : ContinuousOn g (Icc a b))
    (gs : ∀ u ∈ Icc a b, g u ∈ X ∧ f (g u) = u) (hs : s ∈ Ioo a b) {W : Set M}
    (hW : W ∈ 𝓝 (g s)) (single : W ∩ X ⊆ {g s}) : False := by
  have I : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have ev : ∀ᶠ u in 𝓝 s, g u ∈ W ∧ u ∈ Icc a b := by
    filter_upwards [(gc.continuousAt I).preimage_mem_nhds hW, I] with u h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨u, ⟨uW, uI⟩, us⟩ :=
    ((Eventually.filter_mono nhdsWithin_le_nhds ev).and
      (eventually_mem_nhdsWithin : ∀ᶠ u in 𝓝[≠] s, u ∈ ({s}ᶜ : Set ℝ))).exists
  have gu : g u = g s := single ⟨uW, (gs u uI).1⟩
  have e := (gs u uI).2
  rw [gu, (gs s (Ioo_subset_Icc_self hs)).2] at e
  exact us e.symm

/-- Let a section of f rise inside X through each point of O at level at least p, let every
point of X outside O and Y above p be isolated in X, and let Y have finitely many points in X
above p. Then at each level just above a level t at least p, O has at least as many points as
any finite set F of its points at the level t. -/
private lemma climb (sec : ∀ x ∈ O, p ≤ f x → Rises X f x)
    (iso : ∀ z ∈ X, z ∉ O → p < f z → z ∉ Y → ∃ W ∈ 𝓝 z, W ∩ X ⊆ {z})
    (fin : {y | y ∈ Y ∧ y ∈ X ∧ p < f y}.Finite) {t : ℝ} (pt : p ≤ t) {F : Set M}
    (hF : F.Finite) (FO : F ⊆ {x | x ∈ O ∧ f x = t}) :
    ∀ᶠ s in 𝓝[>] t, F.encard ≤ {x | x ∈ O ∧ f x = s}.encard := by
  have sec' : ∀ x, ∃ ε : ℝ, ∃ g : ℝ → M, x ∈ F → 0 < ε ∧ ContinuousOn g (Icc t (t + ε)) ∧
      g t = x ∧ ∀ u ∈ Icc t (t + ε), g u ∈ X ∧ f (g u) = u := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨xO, xt⟩ := FO hx
      obtain ⟨ε, hε, g, gc, g0, gs⟩ := sec x xO (pt.trans_eq xt.symm)
      rw [xt] at gc g0 gs
      exact ⟨ε, g, fun _ => ⟨hε, gc, g0, gs⟩⟩
    · exact ⟨0, fun _ => x, fun h => absurd h hx⟩
  choose ε g hg using sec'
  have tend : ∀ x ∈ F, Tendsto (g x) (𝓝[>] t) (𝓝 x) := fun x hx => by
    obtain ⟨hε, gc, g0, -⟩ := hg x hx
    have h := ((gc t ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT (by linarith))).tendsto
    rwa [g0] at h
  have inside : ∀ᶠ s in 𝓝[>] t, ∀ x ∈ F, s ∈ Ioo t (t + ε x) :=
    hF.eventually_all.mpr fun x hx => Ioo_mem_nhdsGT (by linarith [(hg x hx).1])
  have apart : ∀ᶠ s in 𝓝[>] t, ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → g x s ≠ g x' s :=
    hF.eventually_all.mpr fun x hx => hF.eventually_all.mpr fun x' hx' => by
      by_cases e : x = x'
      · exact Eventually.of_forall fun _ h => absurd e h
      · obtain ⟨U, V, Uo, Vo, xU, x'V, UV⟩ := t2_separation e
        filter_upwards [(tend x hx).eventually (Uo.eventually_mem xU),
          (tend x' hx').eventually (Vo.eventually_mem x'V)] with s h h' _
        exact UV.ne_of_mem h h'
  have miss : ∀ᶠ s in 𝓝[>] t, ∀ y ∈ {y | y ∈ Y ∧ y ∈ X ∧ p < f y}, f y ≠ s :=
    fin.eventually_all.mpr fun y _ => by
      by_cases e : f y = t
      · filter_upwards [eventually_mem_nhdsWithin] with s (hs : t < s)
        rw [e]
        exact hs.ne
      · exact Eventually.filter_mono nhdsWithin_le_nhds
          ((eventually_ne_nhds (Ne.symm e)).mono fun s hs => hs.symm)
  filter_upwards [inside, apart, miss] with s hs hap hmiss
  refine encard_le_encard_of_injOn (f := fun x => g x s) (fun x hx => ?_)
    fun x hx x' hx' e => ?_
  · obtain ⟨-, gc, -, gs⟩ := hg x hx
    obtain ⟨gX, gf⟩ := gs s (Ioo_subset_Icc_self (hs x hx))
    show g x s ∈ O ∧ f (g x s) = s
    refine ⟨?_, gf⟩
    by_contra gO
    have ps : p < f (g x s) := by
      rw [gf]
      exact pt.trans_lt (hs x hx).1
    by_cases gY : g x s ∈ Y
    · exact hmiss _ ⟨gY, gX, ps⟩ gf
    · obtain ⟨W, hW, single⟩ := iso _ gX gO ps gY
      exact pass gc gs (hs x hx) hW single
  · by_contra ne
    exact hap x hx x' hx' ne e

/-- Let X be compact and f continuous on X, let f be injective on X near each point of O at
level at least p and near each point of Y, and let every point of X outside O and Y above p be
isolated in X. Then near a level t above p, X has at each other level at most as many points
as it has points of O or of Y at the level t. -/
private lemma gather (compact : IsCompact X) (cont : ContinuousOn f X)
    (inj : ∀ x ∈ O, p ≤ f x → ∃ W ∈ 𝓝[X] x, InjOn f W)
    (injY : ∀ y ∈ Y, ∃ W ∈ 𝓝[X] y, InjOn f W)
    (iso : ∀ z ∈ X, z ∉ O → p < f z → z ∉ Y → ∃ W ∈ 𝓝 z, W ∩ X ⊆ {z}) {t : ℝ} (pt : p < t) :
    ∀ᶠ s in 𝓝[≠] t,
      {w | w ∈ X ∧ f w = s}.encard ≤ {z | z ∈ X ∧ f z = t ∧ (z ∈ O ∨ z ∈ Y)}.encard := by
  -- an open set around each point of the level t: f is injective on it, or it isolates
  have nb : ∀ z, ∃ U : Set M, z ∈ X → f z = t → IsOpen U ∧ z ∈ U ∧
      ((z ∈ O ∨ z ∈ Y) ∧ InjOn f (U ∩ X) ∨ U ∩ X ⊆ {z}) := by
    intro z
    by_cases hz : z ∈ X ∧ f z = t
    · by_cases zI : ∃ W ∈ 𝓝[X] z, (z ∈ O ∨ z ∈ Y) ∧ InjOn f W
      · obtain ⟨W, hW, zOY, Winj⟩ := zI
        obtain ⟨U, Uo, zU, UW⟩ := mem_nhdsWithin.mp hW
        exact ⟨U, fun _ _ => ⟨Uo, zU, Or.inl ⟨zOY, Winj.mono UW⟩⟩⟩
      · have zO : z ∉ O := fun zO => by
          obtain ⟨W, hW, Winj⟩ := inj z zO (pt.le.trans_eq hz.2.symm)
          exact zI ⟨W, hW, Or.inl zO, Winj⟩
        have zY : z ∉ Y := fun zY => by
          obtain ⟨W, hW, Winj⟩ := injY z zY
          exact zI ⟨W, hW, Or.inr zY, Winj⟩
        obtain ⟨W, hW, single⟩ := iso z hz.1 zO (pt.trans_eq hz.2.symm) zY
        obtain ⟨U, UW, Uo, zU⟩ := mem_nhds_iff.mp hW
        exact ⟨U, fun _ _ => ⟨Uo, zU, Or.inr ((inter_subset_inter_left X UW).trans single)⟩⟩
    · exact ⟨univ, fun hX ht => absurd ⟨hX, ht⟩ hz⟩
  choose U hU using nb
  have closed : IsClosed (X ∩ f ⁻¹' {t}) :=
    cont.preimage_isClosed_of_isClosed compact.isClosed isClosed_singleton
  obtain ⟨I, IZ, cover⟩ := (compact.of_isClosed_subset closed inter_subset_left).elim_nhds_subcover
    U fun z hz => (hU z hz.1 hz.2).1.mem_nhds (hU z hz.1 hz.2).2.1
  have Vo : IsOpen (⋃ z ∈ I, U z) :=
    isOpen_biUnion fun z hz => (hU z (IZ z hz).1 (IZ z hz).2).1
  -- off the open sets, f stays away from t
  have Kc : IsCompact (f '' (X \ ⋃ z ∈ I, U z)) :=
    (compact.diff Vo).image_of_continuousOn (cont.mono sdiff_subset)
  have tK : t ∉ f '' (X \ ⋃ z ∈ I, U z) := by
    rintro ⟨w, ⟨wX, wV⟩, wt⟩
    exact wV (cover ⟨wX, wt⟩)
  filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
    (Kc.isClosed.isOpen_compl.eventually_mem tK), eventually_mem_nhdsWithin] with s sK st
  have pick : ∀ w, ∃ z, w ∈ X → f w = s → z ∈ I ∧ w ∈ U z := by
    intro w
    by_cases hw : w ∈ X ∧ f w = s
    · have wV : w ∈ ⋃ z ∈ I, U z := by
        by_contra wV
        exact sK ⟨w, ⟨hw.1, wV⟩, hw.2⟩
      obtain ⟨z, zI, wz⟩ := mem_iUnion₂.mp wV
      exact ⟨z, fun _ _ => ⟨zI, wz⟩⟩
    · exact ⟨w, fun h h' => absurd ⟨h, h'⟩ hw⟩
  choose φ hφ using pick
  have good : ∀ w, w ∈ X → f w = s → φ w ∈ X ∧ f (φ w) = t ∧ (φ w ∈ O ∨ φ w ∈ Y) ∧
      InjOn f (U (φ w) ∩ X) ∧ w ∈ U (φ w) := by
    intro w wX ws
    obtain ⟨zI, wU⟩ := hφ w wX ws
    obtain ⟨zX, zt⟩ : φ w ∈ X ∧ f (φ w) = t := IZ _ zI
    obtain ⟨-, -, h | h⟩ := hU _ zX zt
    · exact ⟨zX, zt, h.1, h.2, wU⟩
    · have wz : w = φ w := h ⟨wU, wX⟩
      rw [← wz, ws] at zt
      exact absurd zt st
  refine encard_le_encard_of_injOn (f := φ) (fun w hw => ?_) fun w hw w' hw' e => ?_
  · obtain ⟨zX, zt, zOY, -, -⟩ := good w hw.1 hw.2
    exact ⟨zX, zt, zOY⟩
  · obtain ⟨-, -, -, Uinj, wU⟩ := good w hw.1 hw.2
    obtain ⟨-, -, -, -, wU'⟩ := good w' hw'.1 hw'.2
    rw [← e] at wU'
    exact Uinj ⟨wU, hw.1⟩ ⟨wU', hw'.1⟩ (hw.2.trans hw'.2.symm)

/-- Let a section of f rise inside X through each point of O at level at least p, let every
point of X outside O and Y above p be isolated in X, and let Y have finitely many points in X
above p. Then just above a level t at least p, the tally keeps each natural lower bound m it
has at t. -/
private lemma rise (sec : ∀ x ∈ O, p ≤ f x → Rises X f x)
    (iso : ∀ z ∈ X, z ∉ O → p < f z → z ∉ Y → ∃ W ∈ 𝓝 z, W ∩ X ⊆ {z})
    (fin : {y | y ∈ Y ∧ y ∈ X ∧ p < f y}.Finite) {t : ℝ} (pt : p ≤ t) (m : ℕ)
    (hm : (m : ℕ∞) ≤ tally X O Y f p t) : ∀ᶠ s in 𝓝[>] t, (m : ℕ∞) ≤ tally X O Y f p s := by
  rw [tally] at hm
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    ((encard_le_encard fun y (hy : y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y ≤ t) =>
      (⟨hy.1, hy.2.1, hy.2.2.1⟩ : y ∈ {y | y ∈ Y ∧ y ∈ X ∧ p < f y})).trans_lt
        fin.encard_lt_top).ne
  have hmk : ((m - k : ℕ) : ℕ∞) ≤ {x | x ∈ O ∧ f x = t}.encard := by
    rw [ENat.coe_sub, tsub_le_iff_right, hk]
    exact hm
  obtain ⟨F, FO, hF⟩ := exists_subset_encard_eq hmk
  filter_upwards [climb sec iso fin pt (finite_of_encard_eq_coe hF) FO,
    eventually_mem_nhdsWithin] with s hs (ts : t < s)
  have hc : (k : ℕ∞) ≤ {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y ≤ s}.encard :=
    hk.trans_le (encard_le_encard fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.trans ts.le⟩)
  rw [tally]
  calc (m : ℕ∞) ≤ ((m - k : ℕ) : ℕ∞) + k := by exact_mod_cast (by omega : m ≤ m - k + k)
    _ ≤ _ := add_le_add (hF.symm.trans_le hs) hc

/-- Let X be compact, f continuous on X and O a subset of X, let f be injective on X near each
point of O at level at least p and near each point of Y, and let every point of X outside O and
Y above p be isolated in X. Then just below a level t above p, the tally is at most its value
at t. -/
private lemma descend (compact : IsCompact X) (cont : ContinuousOn f X) (sub : O ⊆ X)
    (inj : ∀ x ∈ O, p ≤ f x → ∃ W ∈ 𝓝[X] x, InjOn f W)
    (injY : ∀ y ∈ Y, ∃ W ∈ 𝓝[X] y, InjOn f W)
    (iso : ∀ z ∈ X, z ∉ O → p < f z → z ∉ Y → ∃ W ∈ 𝓝 z, W ∩ X ⊆ {z}) {t : ℝ} (pt : p < t) :
    ∀ᶠ s in 𝓝[<] t, tally X O Y f p s ≤ tally X O Y f p t := by
  filter_upwards [Eventually.filter_mono (nhdsWithin_mono t fun s (hs : s < t) => hs.ne)
    (gather compact cont inj injY iso pt), eventually_mem_nhdsWithin] with s hs (st : s < t)
  have h1 : {x | x ∈ O ∧ f x = s}.encard ≤ {w | w ∈ X ∧ f w = s}.encard :=
    encard_le_encard fun x hx => ⟨sub hx.1, hx.2⟩
  have h2 : {z | z ∈ X ∧ f z = t ∧ (z ∈ O ∨ z ∈ Y)}.encard ≤
      {x | x ∈ O ∧ f x = t}.encard + {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y = t}.encard := by
    refine (encard_le_encard fun z hz => ?_).trans (encard_union_le _ _)
    rcases hz.2.2 with zO | zY
    · exact Or.inl ⟨zO, hz.2.1⟩
    · exact Or.inr ⟨zY, hz.1, pt.trans_eq hz.2.1.symm, hz.2.1⟩
  have dis : Disjoint {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y ≤ s}
      {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y = t} :=
    disjoint_left.mpr fun y hy hy' => by linarith [hy.2.2.2, hy'.2.2.2]
  have h3 : {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y ≤ s}.encard +
      {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y = t}.encard ≤
      {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y ≤ t}.encard := by
    rw [← encard_union_eq dis]
    refine encard_le_encard fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.trans st.le⟩
    · exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.le⟩
  simp only [tally]
  calc _ ≤ {x | x ∈ O ∧ f x = t}.encard + {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y = t}.encard +
        {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y ≤ s}.encard := add_le_add ((h1.trans hs).trans h2) le_rfl
    _ = {x | x ∈ O ∧ f x = t}.encard + ({y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y ≤ s}.encard +
        {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y = t}.encard) := by
      rw [add_assoc, add_comm {y | y ∈ Y ∧ y ∈ X ∧ p < f y ∧ f y = t}.encard]
    _ ≤ _ := add_le_add le_rfl h3

/-- A count that keeps its lower bound m just above each level from p up, and that is at least
its values just below each level above p, keeps from p up the bound m it has at p. -/
private lemma sweep {Φ : ℝ → ℕ∞} {m : ℕ∞}
    (right : ∀ t, p ≤ t → m ≤ Φ t → ∀ᶠ s in 𝓝[>] t, m ≤ Φ s)
    (left : ∀ t, p < t → ∀ᶠ s in 𝓝[<] t, Φ s ≤ Φ t) (hp : m ≤ Φ p) {b : ℝ} (pb : p ≤ b) :
    m ≤ Φ b := by
  by_contra hb
  have pB : p ∈ {t | ∀ s ∈ Icc p t, m ≤ Φ s} := fun s hs => by
    rw [le_antisymm hs.2 hs.1]
    exact hp
  have bdd : BddAbove {t | ∀ s ∈ Icc p t, m ≤ Φ s} := ⟨b, fun t ht => by
    by_contra h
    exact hb (ht b ⟨pb, (not_le.mp h).le⟩)⟩
  have pT : p ≤ sSup {t | ∀ s ∈ Icc p t, m ≤ Φ s} := le_csSup bdd pB
  set T := sSup {t | ∀ s ∈ Icc p t, m ≤ Φ s} with hT
  have below : ∀ s ∈ Ico p T, m ≤ Φ s := fun s hs => by
    obtain ⟨u, uB, su⟩ := exists_lt_of_lt_csSup ⟨p, pB⟩ hs.2
    exact uB s ⟨hs.1, su.le⟩
  have atT : m ≤ Φ T := by
    rcases pT.eq_or_lt with e | lt
    · rw [← e]
      exact hp
    · obtain ⟨s, hs, ms⟩ :=
        ((left T lt).and (Ioo_mem_nhdsLT lt : ∀ᶠ s in 𝓝[<] T, s ∈ Ioo p T)).exists
      exact (below s ⟨ms.1.le, ms.2⟩).trans hs
  obtain ⟨u, Tu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (right T pT atT)
  have Tu' : T < u := Tu
  have mid : (T + u) / 2 ∈ {t | ∀ s ∈ Icc p t, m ≤ Φ s} := fun s hs => by
    rcases lt_trichotomy s T with h | h | h
    · exact below s ⟨hs.1, h⟩
    · rw [h]
      exact atT
    · exact hu ⟨h, by linarith [hs.2]⟩
  have := le_csSup bdd mid
  linarith

end

/-- Let X be a compact set of a metric space, f a real function continuous on X, and O a
subset of X such that through each point of O at level at least p a section of f rises
inside X and f is injective on X near each such point. Let f be injective on X near each
point of a set Y, and let every other point of X outside O above the level p be isolated in
X. Then O has at most as many points at the level p as Y has points of X above p. -/
theorem card_le {M : Type*} [MetricSpace M] {X O Y : Set M} {f : M → ℝ} {p : ℝ}
    (compact : IsCompact X) (cont : ContinuousOn f X) (sub : O ⊆ X)
    (sec : ∀ x ∈ O, p ≤ f x → Rises X f x)
    (inj : ∀ x ∈ O, p ≤ f x → ∃ W ∈ 𝓝[X] x, InjOn f W)
    (injY : ∀ y ∈ Y, ∃ W ∈ 𝓝[X] y, InjOn f W)
    (iso : ∀ z ∈ X, z ∉ O → p < f z → z ∉ Y → ∃ W ∈ 𝓝 z, W ∩ X ⊆ {z}) :
    {x | x ∈ O ∧ f x = p}.encard ≤ {y | y ∈ Y ∧ y ∈ X ∧ p < f y}.encard := by
  by_cases fin : {y | y ∈ Y ∧ y ∈ X ∧ p < f y}.Finite
  swap
  · rw [Infinite.encard_eq fin]
    exact le_top
  obtain ⟨R, hR⟩ := compact.bddAbove_image cont
  -- above the values of f on X the tally counts only points of Y
  have top : tally X O Y f p (max p R + 1) ≤ {y | y ∈ Y ∧ y ∈ X ∧ p < f y}.encard := by
    have empty : {x | x ∈ O ∧ f x = max p R + 1} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := hR (mem_image_of_mem f (sub hx.1))
      linarith [hx.2, le_max_right p R]
    rw [tally, empty, encard_empty, zero_add]
    exact encard_le_encard fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩
  refine ENat.forall_natCast_le_iff_le.mp fun m hm => le_trans ?_ top
  refine sweep (fun t pt => rise sec iso fin pt m) (fun t pt => descend compact cont sub inj injY
    iso pt) ?_ (by linarith [le_max_left p R] : p ≤ max p R + 1)
  rw [tally]
  exact hm.trans le_self_add

end Max.Hypotheses.PolyMax.Offplane.Fibre
