import Max.Hypotheses.PolyMax.Challenge.Path.Axis
import Max.Hypotheses.PolyMax.Challenge.Path.Segment
import Max.Hypotheses.PolyMax.Challenge.Gluing.Integer

/-! # A path from any regular count to at most n−1

Stop just before the collinear endpoint while the frame is still
independent. Nonzero total charge keeps the count stable there.
Small constant translations of the entire path are allowed.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Electrostatics Set Filter Topology Gluing

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : P n}

/-- One straight motion of the sites, at fixed strengths. -/
def Straight (path : ℝ → P n) (q : Fin n → ℝ) : Prop :=
  ∃ p v : Fin n → Space, ∀ t, path t = (p + t • v,q)

theorem Straight.shift {path : ℝ → P n} (h : Straight path q) (a : P n) :
    Straight (fun t => a + path t) (a.2 + q) := by
  obtain ⟨p,v,eq⟩ := h
  refine ⟨a.1+p,v,fun t => ?_⟩
  dsimp only
  rw [eq,add_assoc]
  rfl

theorem move_straight (p : Fin n → Space) (b : Fin n → ℝ) (e : Space) (q : Fin n → ℝ) :
    Straight (fun t => (move p b e t,q)) q := by
  refine ⟨p,fun i => b i • e - p i,fun t => Prod.ext ?_ rfl⟩
  funext i
  change (1-t) • p i + t • (b i • e) = p i + t • (b i • e - p i)
  module

theorem tube {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (cont : Continuous f)
    {V : Set E} {c : ℝ} (mem : ∀ t ∈ Icc 0 c, f t ∈ interior V) :
    ∀ᶠ a in 𝓝 (0 : E), ∀ t ∈ Icc 0 c, a + f t ∈ V := by
  let g (u : E × ℝ) := u.1 + f u.2
  have ct : Continuous g := continuous_fst.add (cont.comp continuous_snd)
  have sub : ({0} : Set E) ×ˢ Icc 0 c ⊆ g ⁻¹' interior V := by
    rintro ⟨a,t⟩ ⟨rfl : a = 0,ht⟩
    change 0 + f t ∈ interior V
    simpa only [zero_add] using mem t ht
  obtain ⟨D,W,hD,_,base,cover,ok⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (isOpen_interior.preimage ct) sub
  filter_upwards [hD.mem_nhds (base (mem_singleton _))] with a ha t ht
  exact interior_subset (ok (show (a,t) ∈ D ×ˢ W from ⟨ha,cover ht⟩))

structure AtCount (z : P n) (k : ℕ) : Prop where
  reg : ∀ x, Equilibrium z.1 z.2 x → Nondegenerate z.1 z.2 x
  count : (equilibria z.2 z.1).encard = k

structure Prepared (z : P n) : Prop where
  inj : Function.Injective z.1
  live : ∀ i, z.2 i ≠ 0
  mass : ∑ i, z.2 i ≠ 0
  frame : Frame z.1

theorem Prepared.good (h : Prepared z) : Good z :=
  ⟨h.inj,h.live,h.mass,h.frame.span⟩

theorem Prepared.near (h : Prepared z) : ∀ᶠ w in 𝓝 z, Good w := by
  have inj := eventually_injective_family (g := fun i (w : P n) => w.1 i)
    (fun i => ((continuous_apply i).comp continuous_fst).continuousAt) h.inj
  have active : ∀ᶠ w in 𝓝 z, ∀ i, w.2 i ≠ 0 := eventually_all.mpr fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt.eventually_ne (h.live i)
  have mass : ∀ᶠ w in 𝓝 z, (∑ i, w.2 i) ≠ 0 :=
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_snd)).continuousAt
      |>.eventually_ne h.mass
  filter_upwards [inj,active,mass,(continuous_fst.tendsto z).eventually h.frame.openAt]
    with w hi hl hm hf
  exact ⟨hi,hl,hm,hf.span⟩

theorem AtCount.sample (h : AtCount z k) (ok : Good z) :
    ∃ A : Sample n k, A.p = z.1 ∧ A.q = z.2 := by
  refine ⟨⟨z.1,z.2,ok.injective,ok.active,ok.mass,h.reg,?_⟩,rfl,rfl⟩
  have eq : {x | Equilibrium z.1 z.2 x} = equilibria z.2 z.1 := Set.ext fun _ => mem_iff.symm
  rw [eq,ncard,h.count,ENat.toNat_coe]

private theorem stable (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (mass : ∑ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∀ᶠ w in 𝓝 (p,q), AtCount w {x | Equilibrium p q x}.ncard := by
  filter_upwards [joint_stability hp hq mass reg isOpen_univ (subset_univ _)] with w h
  refine ⟨h.2.2.2,?_⟩
  rw [show equilibria w.2 w.1 = {x | Equilibrium w.1 w.2 x} from Set.ext fun _ => mem_iff,
    ← h.1.cast_ncard_eq,h.2.1]

theorem AtCount.near (h : AtCount z k) (ok : Good z) :
    ∀ᶠ w in 𝓝 z, AtCount w k := by
  obtain ⟨A,p,q⟩ := h.sample ok
  have H := stable A.inj A.active A.net A.reg
  rwa [A.count,p,q,Prod.mk.eta] at H

private theorem prepare (A : Sample n k) :
    ∃ p, Prepared (p,A.q) ∧ AtCount (p,A.q) k := by
  have h := stable A.inj A.active A.net A.reg
  rw [A.count] at h
  have same : Tendsto (fun p => (p,A.q)) (𝓝 A.p) (𝓝 (A.p,A.q)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have inj := eventually_injective_family (g := fun i (p : Fin n → Space) => p i)
    (fun i => (continuous_apply i).continuousAt) A.inj
  obtain ⟨p,frame,hp,keep⟩ := ((frequently_frame A.p).and_eventually (inj.and (same.eventually h))).exists
  exact ⟨p,⟨hp,A.active,A.net,frame⟩,keep⟩

private theorem endpoint (A : Sample n k) :
    ∃ l ≤ n-1, ∃ c > (0:ℝ), ∃ path : ℝ → P n,
      ContDiff ℝ 2 path ∧ Straight path A.q ∧
      AtCount (path 0) k ∧ AtCount (path c) l ∧
      ∀ t ∈ Icc 0 c, Prepared (path t) ∧ (path t).2 = A.q := by
  obtain ⟨p,h,start⟩ := prepare A
  obtain ⟨b,inj,sign⟩ := signed_heights A.q A.active
  obtain ⟨e,unit,frame⟩ := h.frame.segment A.size h.inj b
  let path (t : ℝ) : P n := (move p b e t,A.q)
  have sm : ContDiff ℝ 2 path := by unfold path move; fun_prop
  have straight : Straight path A.q := move_straight p b e A.q
  have zero : path 0 = (p,A.q) := by
    refine Prod.ext ?_ rfl
    funext i
    simp [path,move]
  have axis (i) : (path 1).1 i = b i • e := by simp [path,move]
  obtain ⟨hi,reg,low⟩ := signed_line A.size A.active unit axis inj sign
  have localEnd := stable hi A.active A.net reg
  let l := {x | Equilibrium (path 1).1 A.q x}.ncard
  have small : l ≤ n-1 := by
    rw [localEnd.self_of_nhds.count] at low
    exact ENat.coe_le_coe.mp low
  have near : ∀ᶠ c in 𝓝[<] (1:ℝ), AtCount (path c) l :=
    ((sm.continuous.tendsto 1).eventually localEnd).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,finish,hc⟩ := (near.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  refine ⟨l,small,c,hc.1,path,sm,straight,zero.symm ▸ start,finish,fun t ht => ?_⟩
  have H := frame t ⟨ht.1,ht.2.trans_lt hc.2⟩
  exact ⟨⟨H.1,A.active,A.net,H.2⟩,rfl⟩

/-- The shift can be chosen from any full-measure set, or any prescribed
dense set. All strengths keep their signs, and the mass keeps its sign. -/
theorem corridor (A : Sample n k) :
    ∃ l ≤ n-1, ∃ c > (0:ℝ), ∃ path : ℝ → P n,
      ContDiff ℝ 2 path ∧ Straight path A.q ∧
      ∀ᶠ a in 𝓝 (0 : P n), AtCount (a + path 0) k ∧ AtCount (a + path c) l ∧
        ∀ t ∈ Icc 0 c, Good (a + path t) ∧ (∀ i, 0 < A.q i * (a + path t).2 i) ∧
          0 < (∑ i, A.q i) * (∑ i, (a + path t).2 i) := by
  obtain ⟨l,small,c,pos,path,sm,straight,start,finish,through⟩ := endpoint A
  have beginning := (through 0 (left_mem_Icc.mpr pos.le)).1.good
  have ending := (through c (right_mem_Icc.mpr pos.le)).1.good
  have add (x : P n) : Tendsto (fun a => a+x) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun a => a+x) by fun_prop).tendsto (0 : P n)
  let V := {z : P n | Good z ∧ (∀ i, 0 < A.q i * z.2 i) ∧ 0 < (∑ i, A.q i) * (∑ i, z.2 i)}
  have mem (t) (ht : t ∈ Icc 0 c) : path t ∈ interior V := by
    obtain ⟨ready,eq⟩ := through t ht
    have signs : ∀ᶠ z : P n in 𝓝 (path t), ∀ i, 0 < A.q i * z.2 i := by
      refine eventually_all.mpr fun i => ?_
      have ct : Continuous (fun z : P n => A.q i * z.2 i) := by fun_prop
      exact ct.continuousAt.eventually (lt_mem_nhds (by
        change 0 < A.q i * (path t).2 i
        rw [eq]; exact mul_self_pos.mpr (A.active i)))
    have net : Continuous (fun z : P n => (∑ i, A.q i) * ∑ i, z.2 i) := by fun_prop
    have hn := net.continuousAt (x := path t) |>.eventually
      (lt_mem_nhds (show 0 < (∑ i, A.q i) * ∑ i, (path t).2 i by
        rw [eq]; exact mul_self_pos.mpr A.net))
    exact mem_interior_iff_mem_nhds.mpr (ready.near.and (signs.and hn))
  refine ⟨l,small,c,pos,path,sm,straight,?_⟩
  filter_upwards [(add _).eventually (start.near beginning),(add _).eventually (finish.near ending),
    tube sm.continuous mem] with a ha hb hc
  exact ⟨ha,hb,hc⟩

end
end Max.Hypotheses.PolyMax.Challenge.Path
