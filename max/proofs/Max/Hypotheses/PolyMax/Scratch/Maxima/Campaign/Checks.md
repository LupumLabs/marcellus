# Compatibility checks between inquiries

Each checked-in Lean proof imports only the library, Mathlib and its own inquiry.
The following tests take place in a separate external Lean file after those modules
are built. They compare the actual predicates and hypotheses. Each block can be run
independently from `proofs/` with the AGENTS.md environment.

## Ridge components and the analytic maximum count

```sh
r=Max.Hypotheses.PolyMax.Scratch.Maxima
lake build "$r.Reduction.Local" "$r.Pole.RidgeBase" "$r.Pole.RidgeCircle" "$r.Pole.DefectExample"
w=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
cat > "$w/Check.lean" <<'LEAN'
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBase
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeCircle
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectExample
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Local

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest
open Electrostatics Challenge Function Pole Pole.Ridge Pole.RidgeArcs
open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k : Fin n}
  {v x : Space} {b a : ℝ} {U : Set Space}

theorem auditPlane (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (ho : IsOpen U) (ha : 0 < a) :
    {x ∈ U | x ∉ Set.range p ∧ ⟪v, x⟫ = b ∧
      IsLocalMaxOn (potential (update q k a) p) {z | ⟪v, z⟫ = b} x ∧
      HasNondegenerateHessianAt (potential (update q k a) p) x}.encard =
      (active p q k v b a U).encard := by
  rw [← RidgeArcs.count hv level ho ha]
  congr 1
  ext z
  exact and_congr_right fun _ => (Reduction.Local.mem_iff_regular_localMax hv level).symm

theorem auditPeak (level : ∀ j, ⟪v, p j⟫ = b) (hx : x ∈ peaks p q k v b U) :
    RidgeCircle.CircleMaximum p q k v b x :=
  (RidgeCircle.point_iff_circleMaximum level).mp (peaks_subset level hx).2

theorem auditNoTwo (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (ho : IsOpen U) (ha : 0 < a) {x y : Space} (hx : x ∈ maximaAt p q k v b a U)
    (hy : y ∈ maximaAt p q k v b a U) (ne : x ≠ y) :
    y ∉ connectedComponentIn (peaks p q k v b U) x := by
  obtain ⟨px, ax⟩ := (mem_maximaAt ha).mp hx
  obtain ⟨_, ay⟩ := (mem_maximaAt ha).mp hy
  intro hyc
  exact ne (charge_injective hv level ho ⟨x, px, rfl⟩ (mem_connectedComponentIn px) hyc
    (ax.trans ay.symm))

#print axioms auditPlane
#print axioms auditPeak
#print axioms auditNoTwo
end Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest
LEAN
lake env lean -DwarningAsError=true "$w/Check.lean"
```

## S1 and dominant pairs

```sh
r=Max.Hypotheses.PolyMax.Scratch.Maxima
lake build "$r.Reduction.Statement" "$r.Duality.Perturb"
w=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
cat > "$w/Check.lean" <<'LEAN'
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Statement
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Perturb

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest

open Challenge Reduction.Statement Duality Duality.Actual Duality.Jet
open scoped RealInnerProductSpace

set_option autoImplicit false

def NoDominant : Prop :=
  ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v : Space} {b : ℝ}
    {e : Space}, Function.Injective p → TwoNegative q k l → Frame p k l v b e →
    ∀ C : Axes v, NoOpposite
      {x | ⟪v, x⟫ = b ∧ (∀ j, x ≠ p j) ∧ Dominant (load (coord C ∘ p) (coord C x) q)}
      (p k) e

theorem dominance_iff : S1 ↔ NoDominant := by
  constructor
  · intro h n p q k l v b e inj signs f C x hx y hy up dn
    obtain ⟨P,Q,ext,ne,hl,hr,pos,hperp,X,Y,mx,my,above,below⟩ :=
      Perturb.straddling C inj f.level hx.1 hy.1 signs.ne signs.left signs.right signs.pos
        f.perp up dn hx.2.1 hy.2.1 hx.2.2 hy.2.2 (by norm_num : (0 : ℝ) < 1)
    exact h ext.1 ⟨ne,hl,hr,pos⟩
      ⟨f.unit,ext.2.1,ext.1.ne ne,f.tangent,hperp,f.nonzero⟩
      X ⟨mx.1,mx.2.1,mx.2.2.2⟩ Y ⟨my.1,my.2.1,my.2.2.2⟩ above below
  intro h n p q k l v b e inj signs f x hx y hy up dn
  obtain ⟨C⟩ := axes f.unit
  have dom (z : Space) (hz : z ∈ maxima p q v b) :=
    dominant_of_max (max_of_crest C f.level hz.2.1 hz.1 hz.2.2)
  exact h inj signs f C x ⟨hx.2.1,(mem_iff.mp hx.1).1,dom x hx⟩
    y ⟨hy.2.1,(mem_iff.mp hy.1).1,dom y hy⟩ up dn

#print axioms dominance_iff
end Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest
LEAN
lake env lean -DwarningAsError=true "$w/Check.lean"
```

## S1, the round pair reduction and the radial test

```sh
r=Max.Hypotheses.PolyMax.Scratch.Maxima
lake build "$r.Reduction.Assembly" "$r.Reduction.Local" "$r.Duality.Converse"
w=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
cat > "$w/Check.lean" <<'LEAN'
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Assembly
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Local
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Converse
namespace Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest

open Challenge Reduction.Statement Duality Duality.Exclusion Duality.Converse
open scoped RealInnerProductSpace
set_option autoImplicit false

theorem separation_iff_s1 : Separates ↔ S1 := by
  constructor
  · intro sep n p q k l v b e inj hq f x hx y hy up dn
    exact Actual.s1 sep f.unit f.level f.distinct (fun j a c => (hq.pos j a c).le)
      f.perp hx.2.1 hy.2.1 up dn hx.1 hy.1 hx.2.2 hy.2.2
  intro h
  apply separates_of_small
  intro m P Q k l v e x y b bound inj ne hk hl pos hv level tan perp up dn mx my
  have nz : e ≠ 0 := fun zero => by simp [zero] at up
  exact h inj ⟨ne,hk,hl,pos⟩ ⟨hv,level,inj.ne ne,tan,perp,nz⟩
    x ⟨mx.1,mx.2.1,mx.down⟩ y ⟨my.1,my.2.1,my.down⟩ up dn

theorem s1_iff_eight : S1 ↔ Eight :=
  separation_iff_s1.symm.trans separates_iff_eight

theorem s1_iff_radial : S1 ↔ Pencil.CircleTest :=
  separation_iff_s1.symm.trans Pencil.separates_iff

theorem p7_bounded (small : Eight) (h : S2) : M :=
  Reduction.Assembly.p7 (s1_iff_eight.mpr small) h

theorem check_local {n : ℕ} {P : Fin n → Space} {Q : Fin n → ℝ} {v x : Space} {b : ℝ}
    (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, P i⟫ = b) (h : ConverseLift.Round P Q v b x) :
    x ∉ Set.range P ∧ ⟪v, x⟫ = b ∧ IsLocalMaxOn (potential Q P) {z | ⟪v, z⟫ = b} x ∧
      HasNondegenerateHessianAt (potential Q P) x :=
  (Reduction.Local.mem_iff_regular_localMax hv level).mp ⟨h.1,h.2.1,h.down⟩

#print axioms separation_iff_s1
#print axioms s1_iff_eight
#print axioms s1_iff_radial
#print axioms p7_bounded
#print axioms check_local
end Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest
LEAN
lake env lean -DwarningAsError=true "$w/Check.lean"
```

## The exact one-near case and the ridge example

```sh
r=Max.Hypotheses.PolyMax.Scratch.Maxima
lake build "$r.Reduction.Statement" "$r.Pole.RidgeExample"
w=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
cat > "$w/Check.lean" <<'LEAN'
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Statement
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeExample

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest
open Reduction.Statement Pole.Ridge Pole.RidgeFar Pole.RidgeBoxPlane
open Pole.RidgeExampleData Pole.RidgeExampleSites
open scoped RealInnerProductSpace
set_option autoImplicit false

theorem one_near_of_s2 (h : S2) : OneNear := by
  intro n P Q i l k v w b f
  have ne : i ≠ l := fun e => f.distinct (congrArg P e)
  have r := h f.inj ⟨ne,f.left,f.right,f.pos⟩
    ⟨f.unit,f.level,f.distinct,f.tangent,f.perp,f.nonzero⟩
  have eq : Reduction.Statement.sources P Q (P i) w = {k} := Pole.RidgeFar.sources f
  have flip : {x ∈ side P i w | Maximum P Q v b x} =
      above (maxima P Q v b) (P i) w := by
    ext z
    exact and_comm
  rw [eq, Set.encard_singleton] at r
  rw [flip]
  simpa only [one_add_one_eq_two] using r

theorem sharp_one (h : OneNear) :
    {z ∈ U | Maximum p q normal 0 z}.encard = 2 :=
  le_antisymm (h single) at_least_two

theorem no_active_old (h : S2) :
    ¬(Pole.RidgeArcs.active p q 2 normal 0 (q 2) U ∩
      Pole.RidgeBase.old p q 2 normal 0 U).Nonempty :=
  fun ho => (Pole.RidgeExample.three_of_old ho).not_ge (one_near_of_s2 h single)

#print axioms one_near_of_s2
#print axioms sharp_one
#print axioms no_active_old
end Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest
LEAN
lake env lean -DwarningAsError=true "$w/Check.lean"
```

## S2 with boundedly many positive labels at each depth

```sh
r=Max.Hypotheses.PolyMax.Scratch.Maxima
lake build "$r.Reduction.Assembly" "$r.Reduction.Local" "$r.Duality.Many" "$r.Pole.RidgeFar"
w=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
cat > "$w/Check.lean" <<'LEAN'
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Assembly
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Many
import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Local
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeFar

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest
open Reduction.Statement Duality.ManyData Duality.ManyCount Duality.Many
open Pole.RidgeFar Pole.Ridge Set
open scoped RealInnerProductSpace ENat

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j k : Fin n}
  {v e : Space} {b : ℝ}

theorem s2_iff_short : S2 ↔ Short := by
  rw [← bound_iff_short]
  constructor
  · intro h n P Q k l w c u sys
    exact h sys.inj ⟨sys.ne,sys.left,sys.right,sys.pos⟩
      ⟨sys.unit,sys.level,sys.inj.ne sys.ne,sys.tangent,sys.perp,sys.nonzero⟩
  intro h n P Q k l w c u inj sg f
  exact h ⟨inj,sg.ne,sg.left,sg.right,sg.pos,f.unit,f.level,f.tangent,f.perp,f.nonzero⟩

theorem p7_short (h : S1) (small : Short) : M :=
  Reduction.Assembly.p7 h (s2_iff_short.mpr small)

theorem zero : At 0 := by
  rintro n ⟨P,Q,k,l,w,c,u,sys,empty,lt⟩
  have none : near P Q (P k) u = ∅ := encard_eq_zero.mp (by rw [← cast_depth, empty]; simp)
  have sub : (peaks P Q w c (P k) u).Subsingleton := by
    have far : ∀ j, j ≠ k → j ≠ l → 0 ≤ Q j ∧ (0 < Q j → ⟪u, P j - P k⟫ ≤ 0) := by
      intro j jk jl
      refine ⟨(sys.pos j jk jl).le, fun hj => le_of_not_gt fun up => ?_⟩
      exact notMem_empty j (none ▸ (show j ∈ near P Q (P k) u from ⟨hj, up⟩))
    have uniq := Pole.Defect.empty_near
      ⟨sys.unit,sys.level,sys.inj.ne sys.ne,sys.tangent,sys.perp,sys.nonzero⟩ far
    exact fun _ hx _ hy => uniq ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩
  exact lt.not_ge (by simpa using encard_le_one_iff_subsingleton.mpr sub)

theorem strict_eq :
    peaks p q v b (p i) e = {z ∈ side p i e | Maximum p q v b z} := by
  ext z
  exact and_comm

theorem one_iff_thirteen : OneNear ↔ Thirteen := by
  rw [← one_iff zero]
  constructor
  · rintro h n ⟨P,Q,i,l,w,c,u,sys,d,lt⟩
    have one : (near P Q (P i) u).encard = 1 := by rw [← cast_depth, d, Nat.cast_one]
    obtain ⟨k, hk⟩ := encard_eq_one.mp one
    have hp : k ∈ near P Q (P i) u := hk.symm ▸ mem_singleton k
    have ki : k ≠ i := fun eq => hp.1.not_ge (eq.symm ▸ sys.left.le)
    have kl : k ≠ l := fun eq => hp.1.not_ge (eq.symm ▸ sys.right.le)
    have far : ∀ j, j ≠ i → j ≠ l → j ≠ k → ⟪u, P j - P i⟫ ≤ 0 := by
      intro j ji jl jk
      by_contra! up
      exact jk (mem_singleton_iff.mp (hk ▸
        (show j ∈ near P Q (P i) u from ⟨sys.pos j ji jl,up⟩)))
    have single : Single P Q i l k w u c :=
      ⟨⟨sys.unit,sys.level,sys.inj.ne sys.ne,sys.tangent,sys.perp,sys.nonzero⟩,
        sys.inj,sys.left,sys.right,ki,kl,sys.pos,hp.2,far⟩
    rw [strict_eq, Nat.cast_one, one_add_one_eq_two] at lt
    exact lt.not_ge (h single)
  intro h n P Q i l k w u c f
  have d : depth P Q (P i) u = 1 := by
    have eq : near P Q (P i) u = {k} := Pole.RidgeFar.sources f
    simp [depth, eq]
  rw [← strict_eq]
  by_contra! lt
  apply h (n := n)
  have ne : i ≠ l := fun e => f.distinct (congrArg P e)
  exact ⟨P,Q,i,l,w,c,u,⟨f.inj,ne,f.left,f.right,f.pos,f.unit,f.level,
    f.tangent,f.perp,f.nonzero⟩,d,by rwa [Nat.cast_one, one_add_one_eq_two]⟩

#print axioms s2_iff_short
#print axioms p7_short
#print axioms zero
#print axioms one_iff_thirteen
end Max.Hypotheses.PolyMax.Scratch.Maxima.CampaignTest
namespace Max.Hypotheses.PolyMax.Scratch.Maxima.ManyReview

open Duality Duality.ManyData Duality.ManyCount Duality.Actual Duality.Jet
open Pole Pole.Ridge Pole.RidgeFar
open Reduction Reduction.Statement Set
open scoped RealInnerProductSpace

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j k : Fin n}
  {v e : Space} {b : ℝ}

theorem peak_eq : peaks p q v b (p i) e = above (maxima p q v b) (p i) e := rfl
theorem source_eq : near p q (p i) e = Reduction.Statement.sources p q (p i) e := rfl

theorem exactly_one (s : System p q i j v b e) :
    depth p q (p i) e = 1 ↔ ∃! k, Single p q i j k v e b := by
  constructor
  · intro d
    have h : (near p q (p i) e).encard = 1 := by rw [← cast_depth, d, Nat.cast_one]
    obtain ⟨k, hk⟩ := encard_eq_one.mp h
    have mem : k ∈ near p q (p i) e := hk.symm ▸ mem_singleton k
    have ki : k ≠ i := fun eq => mem.1.not_ge (eq.symm ▸ s.left.le)
    have kj : k ≠ j := fun eq => mem.1.not_ge (eq.symm ▸ s.right.le)
    refine ⟨k, ⟨⟨s.unit,s.level,s.inj.ne s.ne,s.tangent,s.perp,s.nonzero⟩,s.inj,s.left,
      s.right,ki,kj,s.pos,mem.2,?_⟩, ?_⟩
    · intro l li lj lk
      apply le_of_not_gt
      intro up
      exact lk (mem_singleton_iff.mp (hk ▸
        (show l ∈ near p q (p i) e from ⟨s.pos l li lj,up⟩)))
    intro l single
    exact mem_singleton_iff.mp (hk ▸
      (show l ∈ near p q (p i) e from ⟨s.pos l single.ki single.kl,single.near⟩))
  rintro ⟨k,f,_⟩
  have h : near p q (p i) e = {k} := RidgeFar.sources f
  rw [depth,h,ncard_singleton]

theorem prescribed (s : Single p q i j k v e b)
    (x : Fin 3 ↪ Space) (hx : ∀ a, x a ∈ peaks p q v b (p i) e) (B : Axes v) :
    ∃ (m : ℕ) (_ : m ≤ 15) (f : Fin m ↪ Fin n) (Q : Fin m → ℝ) (a c d : Fin m),
      f a = i ∧ f c = j ∧ f d = k ∧ Single (p ∘ f) Q a c d v e b ∧
      (∀ t, Local.NondegenerateMax (p ∘ f) Q v b (x t) ∧ 0 < ⟪e, x t - p i⟫) ∧
      ∀ t, load (coord B ∘ (p ∘ f)) (coord B (x t)) Q =
        load (coord B ∘ p) (coord B (x t)) q := by
  have ij : i ≠ j := fun eq => s.distinct (congrArg p eq)
  have sys : System p q i j v b e :=
    ⟨s.inj, ij, s.left, s.right, s.pos, s.unit, s.level, s.tangent, s.perp, s.nonzero⟩
  obtain ⟨m,bound,f,Q,a,c,ha,hc,H,_,mpts,loads⟩ := ManyData.compress sys 0 x hx B
  have fr : DefectBasic.Frame (p ∘ f) a c v e b :=
    ⟨H.unit,H.level,H.inj.ne H.ne,H.tangent,H.perp,H.nonzero⟩
  have far (l : Fin m) (la : l ≠ a) (lc : l ≠ c) (lk : f l ≠ k) :
      ⟪e, (p ∘ f) l - (p ∘ f) a⟫ ≤ 0 := by
    rw [Function.comp_apply,Function.comp_apply,ha]
    exact s.far _ (fun e => la (f.injective (e.trans ha.symm)))
      (fun e => lc (f.injective (e.trans hc.symm))) lk
  have present : ∃ d, f d = k := by
    by_contra! missing
    have only := Defect.empty_near (q := Q) fr
      (fun l la lc => ⟨(H.pos l la lc).le,fun _ => far l la lc (missing l)⟩)
    exact x.injective.ne (by decide : (0:Fin 3) ≠ 1)
      (only ⟨(mpts 0).2,(mpts 0).1⟩ ⟨(mpts 1).2,(mpts 1).1⟩)
  obtain ⟨d,hd⟩ := present
  refine ⟨m,bound,f,Q,a,c,d,ha,hc,hd,⟨fr,H.inj,H.left,H.right,?_,?_,H.pos,?_,?_⟩,?_,loads⟩
  · exact fun e => s.ki (hd.symm.trans ((congrArg f e).trans ha))
  · exact fun e => s.kl (hd.symm.trans ((congrArg f e).trans hc))
  · change 0 < ⟪e, p (f d) - p (f a)⟫
    rw [hd,ha]
    exact s.near
  · exact fun l la lc ld => far l la lc (fun e => ld (f.injective (e.trans hd.symm)))
  exact fun t => ⟨Local.nondegenerateMax_of_mem (mpts t).1, (hx t).2⟩

#print axioms exactly_one
#print axioms prescribed
end Max.Hypotheses.PolyMax.Scratch.Maxima.ManyReview
LEAN
lake env lean -DwarningAsError=true "$w/Check.lean"
```
