import Max.Hypotheses.PolyMax.Challenge.Record.Adaptive.Birth
import Max.Hypotheses.PolyMax.Challenge.Record.Exhaustive
import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Residual

/-! # Keeping the two kinds of branch through integer approximation -/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology Set Conditioned

set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {i j : Fin n} {δ τ : ℝ}

/-- A finite family of inherited roots with no exceptionally deep gap. -/
def Inherited (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (δ : ℝ) (m : ℕ) : Prop :=
  ∃ v : Fin m → Space, Function.Injective v ∧
    ∀ k, Nondegenerate p q (v k) ∧ GapFloor p (v k) L δ

theorem Inherited.stable (h : Inherited p q L δ m) :
    ∀ᶠ z in 𝓝 (p,q), Inherited z.1 z.2 L δ m := by
  obtain ⟨v,inj,all⟩ := h
  choose g base cont reg using fun k => regular_branch (all k).1
  have distinct := eventually_injective_family cont (by simpa only [base] using inj)
  have near (k) : Tendsto (g k) (𝓝 (p,q)) (𝓝 (v k)) := (base k) ▸ (cont k)
  have gaps := eventually_all.mpr fun k => (all k).2.stable (all k).1.1.1
    (continuous_fst.tendsto (p,q)) (near k)
  filter_upwards [distinct,eventually_all.mpr reg,gaps] with z a b c
  exact ⟨_,a,fun k => ⟨b k,c k⟩⟩

theorem Inherited.smul (h : Inherited p q L δ m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Inherited (a • p) (b • q) L δ m := by
  obtain ⟨v,inj,all⟩ := h
  exact ⟨a • v,(smul_right_injective Space ha.ne').comp inj,
    fun k => ⟨regular_dilate (all k).1 ha hb.ne',(all k).2.smul ha⟩⟩

/-- The lower bound for each gap is chosen on the original array,
before the strength of the cancelling pair is sent to infinity. -/
theorem inherit_small (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (i : Fin n) {v : Fin m → Space} (inj : Function.Injective v)
    (reg : ∀ k, Nondegenerate p q (v k)) (L : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t, Inherited (duplicate p i) (split q i t) L ε m := by
  have small (k) : ∀ᶠ ε in 𝓝[>] (0:ℝ), GapFloor (duplicate p i) (v k) L ε := by
    obtain ⟨a,ne⟩ := (theta_pos_iff.mp (theta_pos_of_root hp hq (reg k).1 i)).2
    have distinct : duplicate p i i.succ ≠ duplicate p i a.succ := by simpa [duplicate] using ne
    refine gapFloor_small (duplicate_off (reg k).1.1 i) (fun j => ?_) _
    by_cases eq : duplicate p i j = duplicate p i i.succ
    · exact ⟨a.succ,eq.trans_ne distinct⟩
    exact ⟨i.succ,eq⟩
  filter_upwards [eventually_all.mpr small] with ε floors t
  exact ⟨v,inj,fun k => ⟨regular (reg k) i t,floors k⟩⟩

theorem integral_pattern [NeZero n] (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (total : (∑ k, q k) ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (fin : {x | Equilibrium p q x}.Finite) (size : {x | Equilibrium p q x}.ncard = m+1)
    (pairs : ∀ x, Equilibrium p q x → Pair δ p q x i j)
    {U : Set Space} (op : IsOpen U) (con : IsPreconnected U)
    (sub : {x | Equilibrium p q x} ⊆ U)
    (stable : ∀ᶠ z in 𝓝 (p,q), U ⊆ smallField z.1 z.2 τ)
    (old : Inherited p q L δ m) {x : Space} (new : Nondegenerate p q x)
    (ahead : Ahead p q x i j) (h : ℕ) :
    ∃ (a : Fin n → Space) (r : Fin n → ℝ) (v : Fin (m+1) → Space),
      Integral h a r ∧ Exhaustive δ τ a r i j v ∧ Inherited a r L δ m ∧
        ∃ y, Nondegenerate a r y ∧ Ahead a r y i j := by
  have all := eventually_exhaustive hp hq total reg fin size pairs op con sub stable
  obtain ⟨g,base,cont,good⟩ := regular_branch new
  have near : Tendsto g (𝓝 (p,q)) (𝓝 x) := base ▸ cont
  have pass := ahead.stable new.1.1 (continuous_fst.tendsto (p,q))
    (continuous_snd.tendsto (p,q)) near
  obtain ⟨z,⟨a,b,ha,hb,int⟩,⟨v,full⟩,keep,root,margin⟩ :=
    ((frequently_integral h (NeZero.pos n) p q).and_eventually
      (all.and (old.stable.and (good.and pass)))).exists
  exact ⟨_,_,_,int,full.smul ha hb,keep.smul ha hb,a • g z,regular_dilate root ha hb.ne',
    margin.smul ha hb⟩

/-- The strength can be chosen after the required precision L. -/
theorem pattern (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (total : (∑ j, q j) ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    {v : Fin m → Space} (inj : Function.Injective v) (roots : ∀ k, Nondegenerate p q (v k))
    (size : {x | Equilibrium p q x}.ncard = m)
    (i : Fin n) (h L : ℕ) (ang : 0 < δ) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ) (v : Fin (m+1) → Space) (ε : ℝ),
      Integral h a r ∧ 0 < ε ∧ ε < δ ∧ Exhaustive ε τ a r 0 i.succ v ∧ Inherited a r L ε m ∧
        ∃ y, Nondegenerate a r y ∧ Ahead a r y 0 i.succ := by
  let e : Space := EuclideanSpace.single 0 (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨ε,old,small,pos⟩ := ((inherit_small hp hq i inj roots L).and
    (((gt_mem_nhds ang : ∀ᶠ u in 𝓝 (0:ℝ), _).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin)).exists
  obtain ⟨t,sep,y,_,born⟩ :=
    ((exact_connected hp hq (.inl total) reg i he pos low).and (birth_ahead hp i (hq i) he)).exists
  have prior := ((shift_tendsto p i e).prodMk_nhds (tendsto_const_nhds (x := split q i t))).eventually
    (old t).stable
  obtain ⟨s,⟨ok,U,op,con,sub,stable⟩,⟨new,ahead⟩,keep⟩ :=
    (sep.and (born.and (prior.filter_mono nhdsWithin_le_nhds))).exists
  have mass : (∑ k, split q i t k) ≠ 0 := (split_sum q i t).trans_ne total
  obtain ⟨a,r,w,int,all,stay,gain⟩ := integral_pattern ok.sites ok.active mass ok.regular ok.finite
    (ok.count.trans (congrArg (· + 1) size)) ok.pair op con sub stable keep new ahead h
  exact ⟨a,r,w,ε,int,pos,small,all,stay,gain⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
