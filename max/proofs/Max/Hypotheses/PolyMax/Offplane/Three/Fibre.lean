import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Separation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# One point of a fibre, from one summit

A compact set X of a metric space and a real function f, continuous on X.
A subset O of X is the regular part: through each of its points at level
at least p a continuous section of f runs to the right inside X
(`Fibre.Rises`), and f is injective near each of its points above p. The
other points of X above the level p are isolated in X, except possibly
one point y, near which f is injective on X.

`Fibre.subsingleton`: then O has at most one point at the level p.

Proof. The component of a regular point x in the part of X at level at
least p is compact. Its highest point is not regular, since a section
would climb further; it is not isolated, since the component has two
points; so it is y. Two regular points at the level p therefore lie in
one component C, whose summit is y. Take the supremum of the levels
above p at which C has two points. It is attained by two points, by
compactness and injectivity near each point of C. Both are regular,
since y is the only other point and no regular point is at its level.
Their sections give two points at a higher level, against the choice.

The statement is used for the points of a planar region that a map sends
into one line, with f the position along the line.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Fibre

open Set Filter Topology

set_option autoImplicit false

variable {M : Type*} [MetricSpace M] {X O : Set M} {f : M → ℝ} {p : ℝ} {x y : M}

/-- A continuous section of f through x over an interval to the right of f x, with values
in X. -/
def Rises (X : Set M) (f : M → ℝ) (x : M) : Prop :=
  ∃ ε > 0, ∃ g : ℝ → M, ContinuousOn g (Icc (f x) (f x + ε)) ∧ g (f x) = x ∧
    ∀ t ∈ Icc (f x) (f x + ε), g t ∈ X ∧ f (g t) = t

/-- The part of X at level at least p. -/
def above (X : Set M) (f : M → ℝ) (p : ℝ) : Set M :=
  X ∩ f ⁻¹' Ici p

/-- A component of a closed set is closed. -/
private lemma closed_component {F : Set M} (hF : IsClosed F) (x : M) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · exact isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset F x) hF))
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- The values of a section lie in the component of its starting point. -/
private lemma arc {ε : ℝ} {g : ℝ → M} (px : p ≤ f x)
    (gc : ContinuousOn g (Icc (f x) (f x + ε))) (g0 : g (f x) = x) (hε : 0 ≤ ε)
    (gs : ∀ t ∈ Icc (f x) (f x + ε), g t ∈ X ∧ f (g t) = t) {t : ℝ}
    (ht : t ∈ Icc (f x) (f x + ε)) : g t ∈ connectedComponentIn (above X f p) x := by
  have pre : IsPreconnected (g '' Icc (f x) (f x + ε)) := isPreconnected_Icc.image g gc
  have left : f x ∈ Icc (f x) (f x + ε) := ⟨le_rfl,by linarith⟩
  have sub : g '' Icc (f x) (f x + ε) ⊆ above X f p := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨(gs u hu).1,?_⟩
    rw [mem_preimage,mem_Ici,(gs u hu).2]
    exact px.trans hu.1
  exact pre.subset_connectedComponentIn ⟨f x,left,g0⟩ sub ⟨t,ht,rfl⟩

/-- A section reaches a higher point of the component. -/
private lemma higher (px : p ≤ f x) (r : Rises X f x) :
    ∃ w ∈ connectedComponentIn (above X f p) x, f x < f w := by
  obtain ⟨ε,hε,g,gc,g0,gs⟩ := r
  have top : f x + ε ∈ Icc (f x) (f x + ε) := ⟨by linarith,le_rfl⟩
  refine ⟨g (f x + ε),arc px gc g0 hε.le gs top,?_⟩
  rw [(gs _ top).2]
  linarith

/-- Sections from two points at one level reach two points at one higher level. -/
private lemma apart {a b : M} (hab : a ≠ b) (e : f a = f b) (pa : p ≤ f a)
    (ra : Rises X f a) (rb : Rises X f b) :
    ∃ a' ∈ connectedComponentIn (above X f p) a,
      ∃ b' ∈ connectedComponentIn (above X f p) b, a' ≠ b' ∧ f a < f a' ∧ f b' = f a' := by
  obtain ⟨ε,hε,g,gc,g0,gs⟩ := ra
  obtain ⟨η,hη,h,hc,h0,hs⟩ := rb
  have d : 0 < dist a b / 2 := half_pos (dist_pos.mpr hab)
  have la : f a ∈ Icc (f a) (f a + ε) := ⟨le_rfl,by linarith⟩
  have lb : f b ∈ Icc (f b) (f b + η) := ⟨le_rfl,by linarith⟩
  obtain ⟨δ,hδ,near⟩ := Metric.continuousWithinAt_iff.mp (gc (f a) la) _ d
  obtain ⟨θ,hθ,near'⟩ := Metric.continuousWithinAt_iff.mp (hc (f b) lb) _ d
  obtain ⟨τ,τ0,τε,τη,τδ,τθ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε ∧ τ ≤ η ∧ τ < δ ∧ τ < θ := by
    refine ⟨min (min ε η) (min δ θ / 2),?_,?_,?_,?_,?_⟩
    · exact lt_min (lt_min hε hη) (half_pos (lt_min hδ hθ))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans_lt
        ((half_lt_self (lt_min hδ hθ)).trans_le (min_le_left _ _))
    · exact (min_le_right _ _).trans_lt
        ((half_lt_self (lt_min hδ hθ)).trans_le (min_le_right _ _))
  have ta : f a + τ ∈ Icc (f a) (f a + ε) := ⟨by linarith,by linarith⟩
  have tb : f a + τ ∈ Icc (f b) (f b + η) := by
    rw [← e]
    exact ⟨by linarith,by linarith⟩
  refine ⟨g (f a + τ),arc pa gc g0 hε.le gs ta,h (f a + τ),
    arc (e ▸ pa) hc h0 hη.le hs tb,?_,?_,?_⟩
  · intro eq
    have h1 : dist (g (f a + τ)) (g (f a)) < dist a b / 2 :=
      near ta (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos τ0]; exact τδ)
    have h2 : dist (h (f a + τ)) (h (f b)) < dist a b / 2 :=
      near' tb (by rw [Real.dist_eq,← e,add_sub_cancel_left,abs_of_pos τ0]; exact τθ)
    rw [g0] at h1
    rw [h0,← eq] at h2
    have tri := dist_triangle_left a b (g (f a + τ))
    linarith
  · rw [(gs _ ta).2]
    linarith
  · rw [(hs _ tb).2,(gs _ ta).2]

/-- A preconnected set with two points has no point that is isolated in a set that holds
it. -/
private lemma crowded {S T W : Set M} (pre : IsPreconnected S) (ST : S ⊆ T) {a b : M}
    (aS : a ∈ S) (bS : b ∈ S) (ne : b ≠ a) (hW : W ∈ 𝓝 a) (single : W ∩ T ⊆ {a}) : False := by
  obtain ⟨V,VW,Vo,aV⟩ := mem_nhds_iff.mp hW
  obtain ⟨v,vS,vV,va⟩ := pre V {a}ᶜ Vo isOpen_compl_singleton
    (fun v _ => by
      by_cases h : v = a
      · exact Or.inl (h ▸ aV)
      · exact Or.inr h) ⟨a,aS,aV⟩ ⟨b,bS,ne⟩
  exact va (single ⟨VW vV,ST vS⟩)

/-- The component of a regular point holds y, which is its highest point and is higher. -/
private lemma summit (compact : IsCompact X) (cont : ContinuousOn f X) (sub : O ⊆ X)
    (sec : ∀ x ∈ O, p ≤ f x → Rises X f x)
    (iso : ∀ z ∈ X, z ∉ O → p < f z → z ≠ y → ∃ W ∈ 𝓝 z, W ∩ X ⊆ {z})
    (hx : x ∈ O) (px : p ≤ f x) :
    y ∈ connectedComponentIn (above X f p) x ∧ f x < f y ∧
      ∀ w ∈ connectedComponentIn (above X f p) x, f w ≤ f y := by
  have closed : IsClosed (above X f p) :=
    cont.preimage_isClosed_of_isClosed compact.isClosed isClosed_Ici
  have CX : connectedComponentIn (above X f p) x ⊆ X :=
    (connectedComponentIn_subset _ x).trans inter_subset_left
  have xC : x ∈ connectedComponentIn (above X f p) x := mem_connectedComponentIn ⟨sub hx,px⟩
  obtain ⟨z,zC,zmax⟩ := (compact.of_isClosed_subset (closed_component closed x) CX).exists_isMaxOn
    ⟨x,xC⟩ (cont.mono CX)
  have pz : p ≤ f z := (connectedComponentIn_subset _ _ zC).2
  have zO : z ∉ O := fun h => by
    obtain ⟨w,hw,lt⟩ := higher pz (sec z h pz)
    rw [← connectedComponentIn_eq zC] at hw
    exact absurd (isMaxOn_iff.mp zmax w hw) (not_le.mpr lt)
  obtain ⟨w,hw,lt⟩ := higher px (sec x hx px)
  have xz : f x < f z := lt.trans_le (isMaxOn_iff.mp zmax w hw)
  have zy : z = y := by
    by_contra ne
    obtain ⟨W,hW,single⟩ := iso z (CX zC) zO (px.trans_lt xz) ne
    exact crowded isPreconnected_connectedComponentIn CX zC xC (fun h => by
      rw [h] at xz
      exact lt_irrefl _ xz) hW single
  rw [← zy]
  exact ⟨zC,xz,fun w hw => isMaxOn_iff.mp zmax w hw⟩

/-- Let X be a compact set of a metric space, f a real function continuous on X, and O a
subset of X such that through each point of O at level at least p a section of f rises
inside X and f is injective on X near each point of O above the level p. Let f be
injective on X near y, and let every other point of X outside O above the level p be
isolated in X. Then O has at most one point at the level p. -/
theorem subsingleton (compact : IsCompact X) (cont : ContinuousOn f X) (sub : O ⊆ X)
    (sec : ∀ x ∈ O, p ≤ f x → Rises X f x)
    (inj : ∀ x ∈ O, p < f x → ∃ W ∈ 𝓝[X] x, InjOn f W)
    (injy : ∃ W ∈ 𝓝[X] y, InjOn f W)
    (iso : ∀ z ∈ X, z ∉ O → p < f z → z ≠ y → ∃ W ∈ 𝓝 z, W ∩ X ⊆ {z}) :
    {x | x ∈ O ∧ f x = p}.Subsingleton := by
  rintro x₁ ⟨h₁,e₁⟩ x₂ ⟨h₂,e₂⟩
  by_contra ne
  have closed : IsClosed (above X f p) :=
    cont.preimage_isClosed_of_isClosed compact.isClosed isClosed_Ici
  have CX : connectedComponentIn (above X f p) x₁ ⊆ X :=
    (connectedComponentIn_subset _ x₁).trans inter_subset_left
  obtain ⟨yC,-,top⟩ := summit compact cont sub sec iso h₁ e₁.ge
  obtain ⟨yC₂,-,-⟩ := summit compact cont sub sec iso h₂ e₂.ge
  have same : connectedComponentIn (above X f p) x₂ = connectedComponentIn (above X f p) x₁ :=
    (connectedComponentIn_eq yC₂).trans (connectedComponentIn_eq yC).symm
  have x₁C : x₁ ∈ connectedComponentIn (above X f p) x₁ :=
    mem_connectedComponentIn ⟨sub h₁,e₁.ge⟩
  have cC : IsCompact (connectedComponentIn (above X f p) x₁) :=
    compact.of_isClosed_subset (closed_component closed x₁) CX
  have eqC : ∀ c ∈ connectedComponentIn (above X f p) x₁,
      connectedComponentIn (above X f p) c = connectedComponentIn (above X f p) x₁ :=
    fun c hc => (connectedComponentIn_eq hc).symm
  have pc : ∀ c ∈ connectedComponentIn (above X f p) x₁, p ≤ f c := fun c hc =>
    (connectedComponentIn_subset _ _ hc).2
  have only : ∀ c ∈ connectedComponentIn (above X f p) x₁, c ∉ O → p < f c → c = y := by
    intro c cC cO lt
    by_contra cy
    obtain ⟨W,hW,single⟩ := iso c (CX cC) cO lt cy
    exact crowded isPreconnected_connectedComponentIn CX cC x₁C (fun h => by
      rw [h] at e₁
      exact lt.ne' e₁) hW single
  have below : ∀ c ∈ connectedComponentIn (above X f p) x₁, c ∈ O → f c < f y := by
    intro c cC cO
    obtain ⟨w,hw,lt⟩ := higher (pc c cC) (sec c cO (pc c cC))
    rw [eqC c cC] at hw
    exact lt.trans_le (top w hw)
  -- the levels above p at which the component has two points
  obtain ⟨L,hL⟩ : ∃ L : Set ℝ, L = {t | p < t ∧
      ∃ a ∈ connectedComponentIn (above X f p) x₁,
        ∃ b ∈ connectedComponentIn (above X f p) x₁, a ≠ b ∧ f a = t ∧ f b = t} := ⟨_,rfl⟩
  have Lne : L.Nonempty := by
    obtain ⟨a,aC,b,bC,ab,lt,eq⟩ :=
      apart ne (e₁.trans e₂.symm) e₁.ge (sec x₁ h₁ e₁.ge) (sec x₂ h₂ e₂.ge)
    rw [same] at bC
    rw [hL]
    exact ⟨f a,by rw [← e₁]; exact lt,a,aC,b,bC,ab,rfl,eq⟩
  have Lbdd : BddAbove L := ⟨f y,by
    rw [hL]
    rintro t ⟨-,a,aC,-,-,-,rfl,-⟩
    exact top a aC⟩
  have pM : p < sSup L := by
    obtain ⟨t,ht⟩ := Lne
    have pt : p < t := by
      rw [hL] at ht
      exact ht.1
    exact pt.trans_le (le_csSup Lbdd ht)
  obtain ⟨u,-,ulim,uL⟩ := exists_seq_tendsto_sSup Lne Lbdd
  have uL' : ∀ n, ∃ a ∈ connectedComponentIn (above X f p) x₁,
      ∃ b ∈ connectedComponentIn (above X f p) x₁, a ≠ b ∧ f a = u n ∧ f b = u n := fun n => by
    have h := uL n
    rw [hL] at h
    exact h.2
  choose a aC b bC ab fa fb using uL'
  obtain ⟨a',a'C,φ,φm,alim⟩ := cC.tendsto_subseq aC
  obtain ⟨b',b'C,χ,χm,blim⟩ := cC.tendsto_subseq fun n => bC (φ n)
  have alim' : Tendsto (fun n => a (φ (χ n))) atTop (𝓝 a') := alim.comp χm.tendsto_atTop
  have blim' : Tendsto (fun n => b (φ (χ n))) atTop (𝓝 b') := blim
  have ulim' : Tendsto (fun n => u (φ (χ n))) atTop (𝓝 (sSup L)) :=
    ulim.comp (φm.comp χm).tendsto_atTop
  have within : ∀ (c : ℕ → M) (c' : M),
      (∀ n, c n ∈ connectedComponentIn (above X f p) x₁) → Tendsto c atTop (𝓝 c') →
        Tendsto c atTop (𝓝[X] c') := fun c c' cC h =>
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun n => CX (cC n)⟩
  have awithin := within _ a' (fun n => aC (φ (χ n))) alim'
  have bwithin := within _ b' (fun n => bC (φ (χ n))) blim'
  have fa' : f a' = sSup L :=
    tendsto_nhds_unique ((cont a' (CX a'C)).tendsto.comp awithin)
      (by simpa only [Function.comp_def,fa] using ulim')
  have fb' : f b' = sSup L :=
    tendsto_nhds_unique ((cont b' (CX b'C)).tendsto.comp bwithin)
      (by simpa only [Function.comp_def,fb] using ulim')
  have pa' : p < f a' := by
    rw [fa']
    exact pM
  have pb' : p < f b' := by
    rw [fb']
    exact pM
  by_cases eq : a' = b'
  · -- two sequences of distinct points at equal levels tend to one point
    obtain ⟨W,hW,Winj⟩ : ∃ W ∈ 𝓝[X] a', InjOn f W := by
      by_cases aO : a' ∈ O
      · exact inj a' aO pa'
      · rw [only a' a'C aO pa']
        exact injy
    rw [← eq] at bwithin
    obtain ⟨n,na,nb⟩ := ((awithin.eventually_mem hW).and (bwithin.eventually_mem hW)).exists
    exact ab _ (Winj na nb (by rw [fa,fb]))
  · -- both limits are regular, and their sections climb above the supremum
    have aO : a' ∈ O := by
      by_contra h
      have ay := only a' a'C h pa'
      have bO : b' ∈ O := by
        by_contra hb
        exact eq (ay.trans (only b' b'C hb pb').symm)
      have lt := below b' b'C bO
      rw [fb',← fa',ay] at lt
      exact lt_irrefl _ lt
    have bO : b' ∈ O := by
      by_contra h
      have lt := below a' a'C aO
      rw [fa',← fb',only b' b'C h pb'] at lt
      exact lt_irrefl _ lt
    obtain ⟨c,cC,d,dC,cd,lt,dc⟩ := apart eq (fa'.trans fb'.symm) (pc a' a'C)
      (sec a' aO (pc a' a'C)) (sec b' bO (pc b' b'C))
    rw [eqC a' a'C] at cC
    rw [eqC b' b'C] at dC
    have mem : f c ∈ L := by
      rw [hL]
      exact ⟨pa'.trans lt,c,cC,d,dC,cd,rfl,dc⟩
    have le := le_csSup Lbdd mem
    rw [← fa'] at le
    exact absurd le (not_le.mpr lt)

end Max.Hypotheses.PolyMax.Offplane.Fibre
