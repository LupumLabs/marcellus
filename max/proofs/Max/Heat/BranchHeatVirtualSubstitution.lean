import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Equality-complete virtual substitution on a quadratic fibre

The input at a fixed parameter consists of finitely many real quadratics with strict
or closed upper comparisons to zero. Root choices carry a real discriminant guard.
`fiber_iff` proves that the finite candidate list detects exactly the real witnesses.
`Param.evaluate_iff_of_columns` accepts a checked sign oracle on the finite list
of rational event columns of degree at most four. Section isolation and external
coefficient decoding are separate obligations. `Param.cubic_signs_incomplete`
shows that a cubic column budget fails even for a single admitted closed contact.
-/

namespace Max.BranchHeatVirtualSubstitution

inductive Sign where
  | neg | zero | pos
  deriving DecidableEq, Repr

noncomputable def sgn (x : ℝ) : Sign := if x < 0 then .neg else if x = 0 then .zero else .pos

@[simp] theorem sgn_zero : sgn 0 = .zero := by simp [sgn]
theorem sgn_neg {x : ℝ} (h : x < 0) : sgn x = .neg := if_pos h
theorem sgn_pos {x : ℝ} (h : 0 < x) : sgn x = .pos := by simp [sgn,h.not_gt,h.ne']

theorem sgn_scale {d : ℝ} (hd : 0 < d) (x : ℝ) : sgn (d*x)=sgn x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [sgn_neg h,sgn_neg (mul_neg_of_pos_of_neg hd h)]
  · simp [h]
  · rw [sgn_pos h,sgn_pos (mul_pos hd h)]

def lex (s t u : Sign) := if s = .zero then (if t = .zero then u else t) else s

def accepts (strict : Bool) (s : Sign) : Prop := s = .neg ∨ (strict = false ∧ s = .zero)

theorem accepts_sgn (strict : Bool) (x : ℝ) :
    accepts strict (sgn x) ↔ (if strict then x < 0 else x ≤ 0) := by
  rcases lt_trichotomy x 0 with h|h|h
  · cases strict <;> simp [accepts,sgn_neg h,h,h.le]
  · subst x; cases strict <;> simp [accepts]
  · cases strict <;> simp [accepts,sgn_pos h,h.not_ge,h.not_gt]

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

def Quad.eval (q : Quad) (x : ℝ) := q.a*x^2+q.b*x+q.c
def Quad.deriv (q : Quad) : Quad := ⟨0,2*q.a,q.b⟩
def Quad.disc (q : Quad) := q.b^2-4*q.a*q.c

theorem taylor (q : Quad) (r t : ℝ) :
    q.eval (r+t) = q.eval r+q.deriv.eval r*t+q.a*t^2 := by
  simp only [Quad.eval,Quad.deriv]
  ring

private theorem stable_at_zero (f : ℝ → ℝ) (hf : ContinuousAt f 0) (hn : f 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε → sgn (f t)=sgn (f 0) := by
  obtain ⟨ε,hε,he⟩ := Metric.continuousAt_iff.mp hf |f 0| (abs_pos.mpr hn)
  refine ⟨ε,hε,fun t ht hl => ?_⟩
  have h := he (x:=t) (by simpa [Real.dist_eq,abs_of_pos ht] using hl)
  rw [Real.dist_eq] at h
  rcases lt_or_gt_of_ne hn with h0|h0
  · rw [abs_of_neg h0,abs_lt] at h
    rw [sgn_neg h0,sgn_neg (by linarith [h.2])]
  · rw [abs_of_pos h0,abs_lt] at h
    rw [sgn_pos h0,sgn_pos (by linarith [h.1])]

/-- A single, positive, ordinary radius realizes the entire right Taylor sign. -/
theorem lex_near (c b a : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
    sgn (c+b*t+a*t^2)=lex (sgn c) (sgn b) (sgn a) := by
  by_cases hc : c=0
  · subst c
    by_cases hb : b=0
    · subst b
      refine ⟨1,by norm_num,fun t ht _ => ?_⟩
      simpa [lex,mul_comm] using sgn_scale (sq_pos_of_pos ht) a
    · obtain ⟨ε,hε,h⟩ := stable_at_zero (fun t => b+a*t) (by fun_prop) (by simpa using hb)
      refine ⟨ε,hε,fun t ht hl => ?_⟩
      have hn : sgn b ≠ .zero := by rcases lt_or_gt_of_ne hb with h|h <;> simp [sgn_neg,sgn_pos,h]
      rw [show (0:ℝ)+b*t+a*t^2=t*(b+a*t) by ring,sgn_scale ht]
      simpa [lex,hn] using h t ht hl
  · obtain ⟨ε,hε,h⟩ := stable_at_zero (fun t => c+b*t+a*t^2) (by fun_prop) (by simpa using hc)
    have hn : sgn c ≠ .zero := by rcases lt_or_gt_of_ne hc with h|h <;> simp [sgn_neg,sgn_pos,h]
    exact ⟨ε,hε,fun t ht hl => by simpa [lex,hn] using h t ht hl⟩

theorem right_near (q : Quad) (r : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
    sgn (q.eval (r+t))=lex (sgn (q.eval r)) (sgn (q.deriv.eval r)) (sgn q.a) := by
  simpa only [taylor] using lex_near (q.eval r) (q.deriv.eval r) q.a

theorem left_near (q : Quad) : ∃ R : ℝ, ∀ z, z < R →
    sgn (q.eval z)=lex (sgn q.a) (sgn (-q.b)) (sgn q.c) := by
  obtain ⟨ε,hε,h⟩ := lex_near q.a (-q.b) q.c
  refine ⟨-(1/ε),fun z hz => ?_⟩
  have hn : 0 < -z := by linarith [one_div_pos.mpr hε]
  have hs : 1/(-z)<ε := by
    apply (div_lt_iff₀ hn).mpr
    have he := (div_lt_iff₀ hε).mp (show 1/ε < -z by linarith)
    linarith only [he]
  have he := h (1/(-z)) (one_div_pos.mpr hn) hs
  rw [←he,←sgn_scale (sq_pos_of_pos (one_div_pos.mpr hn)) (q.eval z)]
  congr 1
  unfold Quad.eval
  field_simp [(ne_of_lt (show z<0 by linarith))]

/-- The sign-only radical instruction. A negative discriminant is rejected by its
selector guard before this table is used. The equality branch is explicit. -/
def radical (d u w n : Sign) : Sign :=
  if d = .zero ∨ w = .zero then u
  else if u = .zero then w
  else if u = w then u
  else match n with | .pos => u | .neg => w | .zero => .zero

private theorem opposite_pos (u v : ℝ) (hu : 0 < u) (hv : v < 0) :
    sgn (u+v) = sgn (u^2-v^2) := by
  rw [show u^2-v^2=(u-v)*(u+v) by ring,sgn_scale (by linarith)]

private theorem opposite_neg (u v : ℝ) (hu : u < 0) (hv : 0 < v) :
    sgn (-(u+v)) = sgn (u^2-v^2) := by
  rw [show u^2-v^2=(v-u)*(-(u+v)) by ring,sgn_scale (by linarith)]

theorem radical_correct {d : ℝ} (hd : 0 ≤ d) (u w : ℝ) :
    radical (sgn d) (sgn u) (sgn w) (sgn (u^2-w^2*d)) = sgn (u+w*Real.sqrt d) := by
  rcases hd.eq_or_lt with h|h
  · subst d; simp [radical]
  have hsq := Real.sq_sqrt hd
  have hp := Real.sqrt_pos.mpr h
  have norm : u^2-w^2*d=u^2-(w*Real.sqrt d)^2 := by rw [mul_pow,hsq]
  rcases lt_trichotomy u 0 with hu|hu|hu <;> rcases lt_trichotomy w 0 with hw|hw|hw
  · have hn := mul_neg_of_neg_of_pos hw hp
    simp [radical,sgn_pos h,sgn_neg hu,sgn_neg hw,sgn_neg (add_neg hu hn)]
  · subst w; simp [radical]
  · have hn := mul_pos hw hp
    rw [norm,←opposite_neg _ _ hu hn]
    rcases lt_trichotomy (u+w*Real.sqrt d) 0 with hz|hz|hz
    · rw [sgn_pos (neg_pos.mpr hz),sgn_neg hz]
      simp [radical,sgn_pos h,sgn_neg hu,sgn_pos hw]
    · simp [hz,radical,sgn_pos h,sgn_neg hu,sgn_pos hw]
    · rw [sgn_neg (neg_neg_of_pos hz),sgn_pos hz]
      simp [radical,sgn_pos h,sgn_neg hu,sgn_pos hw]
  · subst u
    simp [radical,sgn_pos h,sgn_neg hw,sgn_neg (mul_neg_of_neg_of_pos hw hp)]
  · subst u; subst w; simp [radical]
  · subst u
    simp [radical,sgn_pos h,sgn_pos hw,sgn_pos (mul_pos hw hp)]
  · have hn := mul_neg_of_neg_of_pos hw hp
    rw [norm,←opposite_pos _ _ hu hn]
    rcases lt_trichotomy (u+w*Real.sqrt d) 0 with hz|hz|hz <;>
      simp [radical,sgn_pos h,sgn_pos hu,sgn_neg hw,hz,sgn_neg,sgn_pos]
  · subst w; simp [radical]
  · simp [radical,sgn_pos h,sgn_pos hu,sgn_pos hw,sgn_pos (add_pos hu (mul_pos hw hp))]

inductive RootChoice where
  | linear (p : Quad)
  | quadratic (p : Quad) (plus : Bool)

def orientation (plus : Bool) : ℝ := if plus then 1 else -1

def RootChoice.enabled : RootChoice → Prop
  | .linear p => p.a=0 ∧ p.b≠0
  | .quadratic p _ => p.a≠0 ∧ 0≤p.disc

noncomputable def RootChoice.coord : RootChoice → ℝ
  | .linear p => -p.c/p.b
  | .quadratic p plus => (-p.b+orientation plus*Real.sqrt p.disc)/(2*p.a)

def U (p q : Quad) := q.a*(p.b^2+p.disc)-2*p.a*p.b*q.b+4*p.a^2*q.c
def W (p q : Quad) (plus : Bool) := orientation plus*(2*p.a*q.b-2*q.a*p.b)
def N (p q : Quad) (plus : Bool) := (U p q)^2-(W p q plus)^2*p.disc
def numerator (p q : Quad) := q.a*p.c^2-q.b*p.c*p.b+q.c*p.b^2

theorem quadratic_identity (p q : Quad) (plus : Bool) (ha : p.a ≠ 0) (hd : 0 ≤ p.disc) :
    4*p.a^2*q.eval (RootChoice.coord (.quadratic p plus))=U p q+W p q plus*Real.sqrt p.disc := by
  have hs := Real.sq_sqrt hd
  cases plus <;> unfold RootChoice.coord U W orientation Quad.eval <;> simp only [Bool.false_eq_true,
    ↓reduceIte,neg_one_mul,one_mul] <;> field_simp [ha] <;> linear_combination 4*q.a*hs

theorem linear_identity (p q : Quad) (hb : p.b ≠ 0) :
    p.b^2*q.eval (RootChoice.coord (.linear p))=numerator p q := by
  unfold RootChoice.coord numerator Quad.eval
  field_simp [hb]
  ring

noncomputable def RootChoice.signAt : RootChoice → Quad → Sign
  | .linear p,q => sgn (numerator p q)
  | .quadratic p plus,q => radical (sgn p.disc) (sgn (U p q)) (sgn (W p q plus)) (sgn (N p q plus))

theorem RootChoice.signAt_correct (r : RootChoice) (he : r.enabled) (q : Quad) :
    r.signAt q=sgn (q.eval r.coord) := by
  cases r with
  | linear p =>
    change sgn (numerator p q)=_
    rw [←linear_identity p q he.2,sgn_scale (sq_pos_of_ne_zero he.2)]
  | quadratic p plus =>
    simp only [RootChoice.signAt,N]
    rw [radical_correct he.2,←quadratic_identity p q plus he.1 he.2,
      sgn_scale (mul_pos (by norm_num) (sq_pos_of_ne_zero he.1))]

/-- Genuine constants, including identically zero specializations, supply no root
selector. Repeated quadratic roots deliberately supply two selectors. -/
noncomputable def Quad.choices (q : Quad) : List RootChoice :=
  if q.a=0 then (if q.b=0 then [] else [.linear q]) else [.quadratic q true,.quadratic q false]

theorem choice_of_root (p : Quad) (x : ℝ) (nc : p.a ≠ 0 ∨ p.b ≠ 0) (hz : p.eval x=0) :
    ∃ r ∈ p.choices, r.enabled ∧ r.coord=x := by
  by_cases ha : p.a=0
  · have hb := nc.resolve_left (not_not.mpr ha)
    refine ⟨.linear p,by simp [Quad.choices,ha,hb],⟨ha,hb⟩,?_⟩
    change -p.c/p.b=x
    apply (div_eq_iff hb).mpr
    unfold Quad.eval at hz
    rw [ha] at hz
    linarith
  · have hd : p.disc=(2*p.a*x+p.b)^2 := by
      unfold Quad.disc
      unfold Quad.eval at hz
      linear_combination -(4*p.a)*hz
    have hn : 0 ≤ p.disc := hd.symm ▸ sq_nonneg _
    have hs := (sq_eq_sq_iff_eq_or_eq_neg).mp (hd.symm.trans (Real.sq_sqrt hn).symm)
    have hd' : 2*p.a≠0 := mul_ne_zero (by norm_num) ha
    rcases hs with h|h
    · refine ⟨.quadratic p true,by simp [Quad.choices,ha],⟨ha,hn⟩,?_⟩
      change (-p.b+1*Real.sqrt p.disc)/(2*p.a)=x
      apply (div_eq_iff hd').mpr
      linarith only [h]
    · refine ⟨.quadratic p false,by simp [Quad.choices,ha],⟨ha,hn⟩,?_⟩
      change (-p.b+(-1)*Real.sqrt p.disc)/(2*p.a)=x
      apply (div_eq_iff hd').mpr
      linarith only [h]

theorem choice_is_root (p : Quad) (r : RootChoice) (hr : r∈p.choices) (he : r.enabled) :
    p.eval r.coord=0 := by
  by_cases ha : p.a=0
  · by_cases hb : p.b=0
    · simp [Quad.choices,ha,hb] at hr
    · simp [Quad.choices,ha,hb] at hr
      subst r
      change p.a*(-p.c/p.b)^2+p.b*(-p.c/p.b)+p.c=0
      rw [ha]
      field_simp [hb]
      ring
  · simp [Quad.choices,ha] at hr
    have kernel (s : Bool) (h : (RootChoice.quadratic p s).enabled) :
        p.eval (RootChoice.coord (.quadratic p s))=0 := by
      have eqn := quadratic_identity p p s ha h.2
      have hu : U p p=0 := by unfold U Quad.disc; ring
      have hw : W p p s=0 := by unfold W; ring
      rw [hu,hw,zero_mul,add_zero] at eqn
      exact (mul_eq_zero.mp eqn).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
    rcases hr with rfl|rfl <;> exact kernel _ he

structure Atom where
  q : Quad
  strict : Bool

inductive Candidate where
  | leftTail
  | point (root : RootChoice)
  | rightOf (root : RootChoice)

def Candidate.enabled : Candidate → Prop
  | .leftTail => True
  | .point r | .rightOf r => r.enabled

noncomputable def Candidate.signFor : Candidate → Quad → Sign
  | .leftTail,q => lex (sgn q.a) (sgn (-q.b)) (sgn q.c)
  | .point r,q => r.signAt q
  | .rightOf r,q => lex (r.signAt q) (r.signAt q.deriv) (sgn q.a)

noncomputable def sources (A : List Atom) := A.flatMap (fun p => p.q.choices)

noncomputable def candidates (A : List Atom) : List Candidate :=
  .leftTail :: (sources A).flatMap (fun r => [.point r,.rightOf r])

def feasibleAt (A : List Atom) (x : ℝ) : Prop :=
  ∀ p ∈ A, if p.strict then p.q.eval x < 0 else p.q.eval x ≤ 0

def success (A : List Atom) (s : Candidate) : Prop :=
  s.enabled ∧ ∀ p ∈ A, accepts p.strict (s.signFor p.q)

private theorem cell_sign (q : Quad) {a b : ℝ} (hab : a ≤ b)
    (free : ∀ x ∈ Set.Icc a b, q.eval x ≠ 0) : sgn (q.eval a)=sgn (q.eval b) := by
  have ca : ContinuousOn q.eval (Set.Icc a b) := by unfold Quad.eval; fun_prop
  have hna := free a ⟨le_rfl,hab⟩
  have hnb := free b ⟨hab,le_rfl⟩
  rcases lt_or_gt_of_ne hna with ha|ha <;> rcases lt_or_gt_of_ne hnb with hb|hb
  · rw [sgn_neg ha,sgn_neg hb]
  · obtain ⟨x,hx,eqn⟩ := intermediate_value_Icc hab ca (show (0:ℝ)∈Set.Icc (q.eval a) (q.eval b) from ⟨ha.le,hb.le⟩)
    exact (free x hx eqn).elim
  · obtain ⟨x,hx,eqn⟩ := intermediate_value_Icc' hab ca (show (0:ℝ)∈Set.Icc (q.eval b) (q.eval a) from ⟨hb.le,ha.le⟩)
    exact (free x hx eqn).elim
  · rw [sgn_pos ha,sgn_pos hb]

private noncomputable def roots (A : List Atom) : Finset ℝ := by
  classical
  exact ((sources A).toFinset.filter fun r => r.enabled).image RootChoice.coord

private theorem mem_roots {A : List Atom} {x : ℝ} :
    x∈roots A ↔ ∃ r ∈ sources A, r.enabled ∧ r.coord=x := by
  classical
  simp only [roots,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor <;> rintro ⟨r,h⟩
  · exact ⟨r,h.1.1,h.1.2,h.2⟩
  · exact ⟨r,⟨h.1,h.2.1⟩,h.2.2⟩

private theorem no_cross {A : List Atom} {a b : ℝ} (hab : a ≤ b)
    (free : ∀ x ∈ Set.Icc a b, x ∉ roots A) (p : Atom) (hp : p∈A) :
    sgn (p.q.eval a)=sgn (p.q.eval b) := by
  by_cases nc : p.q.a≠0 ∨ p.q.b≠0
  · apply cell_sign p.q hab
    intro x hx hzero
    obtain ⟨r,hr,he,eqn⟩ := choice_of_root p.q x nc hzero
    exact free x hx (mem_roots.mpr ⟨r,List.mem_flatMap.mpr ⟨p,hp,hr⟩,he,eqn⟩)
  · push Not at nc
    simp [Quad.eval,nc.1,nc.2]

/-- Shared finite-conjunction right neighbourhood. The minimum radius is taken
in the proof and is absent from the finite sign evaluator. -/
theorem common_right (A : List Atom) (r : RootChoice) (hg : r.enabled) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε → ∀ p ∈ A,
      sgn (p.q.eval (r.coord+t))=(Candidate.rightOf r).signFor p.q := by
  induction A with
  | nil => exact ⟨1,by norm_num,by simp⟩
  | cons p A ih =>
    obtain ⟨a,ha,hp⟩ := right_near p.q r.coord
    obtain ⟨b,hb,hA⟩ := ih
    refine ⟨min a b,lt_min ha hb,fun t ht hl v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · simpa only [Candidate.signFor,RootChoice.signAt_correct r hg] using hp t ht (lt_min_iff.mp hl).1
    · exact hA t ht (lt_min_iff.mp hl).2 v hv

theorem common_left (A : List Atom) : ∃ R : ℝ, ∀ z, z < R → ∀ p ∈ A,
    sgn (p.q.eval z)=Candidate.leftTail.signFor p.q := by
  induction A with
  | nil => exact ⟨0,by simp⟩
  | cons p A ih =>
    obtain ⟨a,hp⟩ := left_near p.q
    obtain ⟨b,hA⟩ := ih
    refine ⟨min a b,fun z hz v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hp z (lt_min_iff.mp hz).1
    · exact hA z (lt_min_iff.mp hz).2 v hv

private theorem point_mem {A : List Atom} {r : RootChoice} (hr : r∈sources A) :
    Candidate.point r∈candidates A := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)

private theorem right_mem {A : List Atom} {r : RootChoice} (hr : r∈sources A) :
    Candidate.rightOf r∈candidates A := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)

private theorem success_witness {A : List Atom} {s : Candidate} (hs : success A s) :
    ∃ x,feasibleAt A x := by
  obtain ⟨hg,h⟩ := hs
  suffices ∃ x,∀ p∈A, sgn (p.q.eval x)=s.signFor p.q by
    obtain ⟨x,hx⟩ := this
    exact ⟨x,fun p hp => (accepts_sgn ..).mp (hx p hp ▸ h p hp)⟩
  cases s with
  | leftTail =>
    obtain ⟨R,hR⟩ := common_left A
    exact ⟨R-1,hR _ (by linarith)⟩
  | point r => exact ⟨r.coord,fun p _ => (r.signAt_correct hg p.q).symm⟩
  | rightOf r =>
    obtain ⟨ε,hε,h⟩ := common_right A r hg
    exact ⟨r.coord+ε/2,h _ (by linarith) (by linarith)⟩

/-- Fibre quantifier elimination. The right side is a finite sign program. Strict
and closed atoms share this theorem, and coincident selectors may be repeated. -/
theorem fiber_iff (A : List Atom) :
    (∃ x : ℝ, feasibleAt A x) ↔ ∃ s∈candidates A, success A s := by
  classical
  refine ⟨?_,fun ⟨_,_,hs⟩ => success_witness hs⟩
  rintro ⟨x,hx⟩
  have hx' (p) (hp : p∈A) : accepts p.strict (sgn (p.q.eval x)) := (accepts_sgn ..).mpr (hx p hp)
  by_cases atRoot : x∈roots A
  · obtain ⟨r,hr,hg,he⟩ := mem_roots.mp atRoot
    refine ⟨.point r,point_mem hr,hg,fun p hp => ?_⟩
    simpa only [Candidate.signFor,r.signAt_correct hg,he] using hx' p hp
  let before := (roots A).filter fun r => r<x
  by_cases existsBefore : before.Nonempty
  · let b := before.max' existsBefore
    have hm : b∈before := Finset.max'_mem ..
    obtain ⟨hb,hbx⟩ := Finset.mem_filter.mp hm
    obtain ⟨r,hr,hg,he⟩ := mem_roots.mp hb
    obtain ⟨ε,hε,hR⟩ := common_right A r hg
    let t := min ε (x-b)/2
    have ht : 0<t := by dsimp [t]; positivity
    have hlt : t<ε := by dsimp [t]; linarith [min_le_left ε (x-b)]
    have htx : b+t≤x := by dsimp [t]; linarith [min_le_right ε (x-b)]
    have gap (z) (hz : z∈Set.Icc (b+t) x) (hroot : z∈roots A) : False := by
      have hne : z≠x := fun eqn => atRoot (eqn ▸ hroot)
      have hbefore : z∈before := Finset.mem_filter.mpr ⟨hroot,lt_of_le_of_ne hz.2 hne⟩
      have hmax : z≤b := Finset.le_max' _ _ hbefore
      linarith [hz.1]
    refine ⟨.rightOf r,right_mem hr,hg,fun p hp => ?_⟩
    have hv := hR t ht hlt p hp
    rw [he] at hv
    rw [←hv,no_cross htx gap p hp]
    exact hx' p hp
  · obtain ⟨R,hR⟩ := common_left A
    let z := min R x-1
    have hz : z<R := by dsimp [z]; linarith [min_le_left R x]
    have hzx : z≤x := by dsimp [z]; linarith [min_le_right R x]
    have gap (y) (hy : y∈Set.Icc z x) (hroot : y∈roots A) : False := by
      have hne : y≠x := fun eqn => atRoot (eqn ▸ hroot)
      exact existsBefore ⟨y,Finset.mem_filter.mpr ⟨hroot,lt_of_le_of_ne hy.2 hne⟩⟩
    refine ⟨.leftTail,List.mem_cons_self,True.intro,fun p hp => ?_⟩
    rw [←hR z hz p hp,no_cross hzx gap p hp]
    exact hx' p hp

/-! ## Rational event columns and their evaluation interface -/

namespace Param
open Polynomial

/-- Coefficients in the accepted fragment. The last condition is structural and
ensures every linear selector has a constant denominator throughout parameter space. -/
structure Family where
  a : ℚ
  b : ℚ[X]
  c : ℚ[X]
  db : b.natDegree ≤ 1
  dc : c.natDegree ≤ 2
  linear : a=0 → b=C (b.coeff 0)

noncomputable def value (α : ℝ) : ℚ[X] →+* ℝ := eval₂RingHom (Rat.castHom ℝ) α

@[simp] theorem value_C (α : ℝ) (k : ℚ) : value α (C k)=(k:ℝ) := by simp [value]

noncomputable def Family.specialize (p : Family) (α : ℝ) : Quad := ⟨p.a,value α p.b,value α p.c⟩

noncomputable def Family.derivative (p : Family) : Family :=
  ⟨0,C (2*p.a),p.b,by rw [natDegree_C]; decide,p.db.trans (by decide),by intro _; rw [coeff_C_zero]⟩

theorem specialize_derivative (p : Family) (α : ℝ) :
    p.derivative.specialize α=(p.specialize α).deriv := by
  simp [Family.derivative,Family.specialize,Quad.deriv]

def signFactor (plus : Bool) : ℚ := if plus then 1 else -1

noncomputable def delta (p : Family) := p.b^2-C (4*p.a)*p.c
noncomputable def ucol (p q : Family) :=
  C q.a*(p.b^2+delta p)-C (2*p.a)*(p.b*q.b)+C (4*p.a^2)*q.c
noncomputable def wcol (p q : Family) (s : Bool) :=
  C (2*signFactor s)*(C p.a*q.b-C q.a*p.b)
noncomputable def normCol (p q : Family) (s : Bool) := ucol p q ^2 - wcol p q s ^2 * delta p
noncomputable def linCol (p q : Family) :=
  C q.a*p.c^2-C (p.b.coeff 0)*(q.b*p.c)+C (p.b.coeff 0 ^2)*q.c

private theorem plus_bound {p q : ℚ[X]} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p+q).natDegree ≤ k := (natDegree_add_le _ _).trans (max_le hp hq)
private theorem minus_bound {p q : ℚ[X]} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p-q).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hp hq)
private theorem times_bound {p q : ℚ[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p*q).natDegree ≤ m+n := natDegree_mul_le.trans (Nat.add_le_add hp hq)
private theorem square_bound {p : ℚ[X]} {m : ℕ} (hp : p.natDegree ≤ m) :
    (p^2).natDegree ≤ m+m := by simpa [pow_two] using times_bound hp hp
private theorem scale_bound (k : ℚ) {p : ℚ[X]} {m : ℕ} (hp : p.natDegree ≤ m) :
    (C k*p).natDegree ≤ m := (natDegree_C_mul_le ..).trans hp

theorem degree_delta (p : Family) : (delta p).natDegree ≤ 2 :=
  minus_bound (square_bound p.db) (scale_bound _ p.dc)

theorem degree_u (p q : Family) : (ucol p q).natDegree ≤ 2 :=
  plus_bound (minus_bound (scale_bound _ (plus_bound (square_bound p.db) (degree_delta p)))
    (scale_bound _ (times_bound p.db q.db))) (scale_bound _ q.dc)

theorem degree_w (p q : Family) (s : Bool) : (wcol p q s).natDegree ≤ 1 :=
  scale_bound _ (minus_bound (scale_bound _ q.db) (scale_bound _ p.db))

theorem degree_norm (p q : Family) (s : Bool) : (normCol p q s).natDegree ≤ 4 :=
  minus_bound (square_bound (degree_u p q)) (times_bound (square_bound (degree_w p q s)) (degree_delta p))

theorem degree_linear (p q : Family) : (linCol p q).natDegree ≤ 4 :=
  plus_bound (minus_bound (scale_bound _ (square_bound p.dc))
    ((scale_bound _ (times_bound q.db p.dc)).trans (by decide))) ((scale_bound _ q.dc).trans (by decide))

theorem delta_at (α : ℝ) (p : Family) : value α (delta p)=(p.specialize α).disc := by
  simp [delta,Family.specialize,Quad.disc]

theorem u_at (α : ℝ) (p q : Family) : value α (ucol p q)=U (p.specialize α) (q.specialize α) := by
  simp [ucol,U,Family.specialize,delta_at]
  ring

theorem w_at (α : ℝ) (p q : Family) (s : Bool) :
    value α (wcol p q s)=W (p.specialize α) (q.specialize α) s := by
  cases s <;> simp [wcol,W,Family.specialize,orientation,signFactor] <;> ring

theorem norm_at (α : ℝ) (p q : Family) (s : Bool) :
    value α (normCol p q s)=N (p.specialize α) (q.specialize α) s := by
  simp [normCol,N,u_at,w_at,delta_at]

theorem linear_coefficient (α : ℝ) (p : Family) (ha : p.a=0) :
    value α p.b = (p.b.coeff 0:ℝ) := by
  conv_lhs => rw [p.linear ha]
  exact value_C ..

theorem linear_at (α : ℝ) (p q : Family) (ha : p.a=0) :
    value α (linCol p q)=numerator (p.specialize α) (q.specialize α) := by
  simp [linCol,numerator,Family.specialize,linear_coefficient α p ha]
  ring

/-- Every invocation of the sign evaluator receives an at-most-quartic column.
No assumption about a certificate producer is embedded in this type. -/
abbrev Column := {p : ℚ[X] // p.natDegree ≤ 4}
abbrev Oracle := Column → Sign

noncomputable def actual (α : ℝ) : Oracle := fun p => sgn (value α p.val)

inductive Selector where
  | leftTail
  | linear (p : Family) (right : Bool)
  | quadratic (p : Family) (plus right : Bool)

/-- Finite sign expressions keep the exact arithmetic dependencies beside the rules
which consume them. Enumeration may retain duplicate columns. -/
inductive Expression where
  | read (c : Column)
  | first (x y z : Expression)
  | radicalCase (d u w n : Expression)

def Expression.run (e : Expression) (o : Oracle) : Sign :=
  match e with
  | .read c => o c
  | .first x y z => lex (x.run o) (y.run o) (z.run o)
  | .radicalCase d u w n => radical (d.run o) (u.run o) (w.run o) (n.run o)

def Expression.reads : Expression → List Column
  | .read c => [c]
  | .first x y z => x.reads++y.reads++z.reads
  | .radicalCase d u w n => d.reads++u.reads++w.reads++n.reads

theorem Expression.run_congr (e : Expression) (o v : Oracle)
    (h : ∀ c∈e.reads,o c=v c) : e.run o=e.run v := by
  induction e with
  | read c => exact h c (by simp [reads])
  | first x y z hx hy hz =>
    simp only [run]
    rw [hx (fun c hc => h c (by simp [reads,hc])),hy (fun c hc => h c (by simp [reads,hc])),
      hz (fun c hc => h c (by simp [reads,hc]))]
  | radicalCase d u w n hd hu hw hn =>
    simp only [run]
    rw [hd (fun c hc => h c (by simp [reads,hc])),hu (fun c hc => h c (by simp [reads,hc])),
      hw (fun c hc => h c (by simp [reads,hc])),hn (fun c hc => h c (by simp [reads,hc]))]

noncomputable def deltaColumn (p : Family) : Column := ⟨delta p,(degree_delta p).trans (by decide)⟩

noncomputable def quadCode (p q : Family) (s : Bool) : Expression :=
  .radicalCase (.read (deltaColumn p)) (.read ⟨ucol p q,(degree_u p q).trans (by decide)⟩)
    (.read ⟨wcol p q s,(degree_w p q s).trans (by decide)⟩) (.read ⟨normCol p q s,degree_norm p q s⟩)

noncomputable def linearCode (p q : Family) : Expression := .read ⟨linCol p q,degree_linear p q⟩
noncomputable def leadingCode (q : Family) : Expression := .read ⟨C q.a,by simp⟩

noncomputable def Selector.code (s : Selector) (q : Family) : Expression :=
  match s with
  | .leftTail => .first (leadingCode q) (.read ⟨-q.b,by simpa using q.db.trans (show 1≤4 by decide)⟩)
      (.read ⟨q.c,q.dc.trans (by decide)⟩)
  | .linear p right => if right then .first (linearCode p q) (linearCode p q.derivative) (leadingCode q) else linearCode p q
  | .quadratic p plus right => if right then .first (quadCode p q plus) (quadCode p q.derivative plus) (leadingCode q)
    else quadCode p q plus

noncomputable def Selector.test (s : Selector) (o : Oracle) (q : Family) : Sign := (s.code q).run o

/-- Disabling a nonreal quadratic branch precedes the atom tests. -/
noncomputable def Selector.guard (s : Selector) (o : Oracle) : Prop :=
  match s with
  | .leftTail => True
  | .linear p _ => p.a=0 ∧ p.b.coeff 0≠0
  | .quadratic p _ _ => p.a≠0 ∧ o ⟨delta p,(degree_delta p).trans (by decide)⟩≠.neg

noncomputable def Selector.sample (s : Selector) (α : ℝ) : Candidate :=
  match s with
  | .leftTail => .leftTail
  | .linear p right => if right then .rightOf (.linear (p.specialize α)) else .point (.linear (p.specialize α))
  | .quadratic p plus right => if right then .rightOf (.quadratic (p.specialize α) plus) else .point (.quadratic (p.specialize α) plus)

private theorem quadraticSign_actual (α : ℝ) (p q : Family) (s : Bool) :
    (quadCode p q s).run (actual α)=(RootChoice.quadratic (p.specialize α) s).signAt (q.specialize α) := by
  simp [quadCode,Expression.run,deltaColumn,actual,RootChoice.signAt,delta_at,u_at,w_at,norm_at]

private theorem linearSign_actual (α : ℝ) (p q : Family) (ha : p.a=0) :
    (linearCode p q).run (actual α)=(RootChoice.linear (p.specialize α)).signAt (q.specialize α) := by
  simp [linearCode,Expression.run,actual,RootChoice.signAt,linear_at α p q ha]

theorem guard_correct (s : Selector) (α : ℝ) : s.guard (actual α) ↔ (s.sample α).enabled := by
  cases s with
  | leftTail => rfl
  | linear p right =>
    cases right <;> simp only [Selector.guard,Selector.sample,↓reduceIte,Bool.false_eq_true,
      Candidate.enabled,RootChoice.enabled,Family.specialize]
    all_goals
      by_cases ha : p.a=0
      · simp [ha,linear_coefficient α p ha]
      · simp [ha]
  | quadratic p plus right =>
    have hd : sgn (value α (delta p))≠.neg ↔ 0≤(p.specialize α).disc := by
      rw [delta_at]
      rcases lt_trichotomy (p.specialize α).disc 0 with h|h|h
      · simp [sgn_neg h,h.not_ge]
      · simp [h]
      · simp [sgn_pos h,h.le]
    cases right <;> simp [Selector.guard,Selector.sample,Candidate.enabled,RootChoice.enabled,actual,hd,Family.specialize]

private theorem leading_actual (α : ℝ) (q : Family) :
    (leadingCode q).run (actual α)=sgn (q.specialize α).a := by simp [leadingCode,Expression.run,actual,Family.specialize]

theorem test_correct (s : Selector) (α : ℝ) (h : s.guard (actual α)) (q : Family) :
    s.test (actual α) q=(s.sample α).signFor (q.specialize α) := by
  cases s with
  | leftTail => simp [Selector.test,Selector.code,Expression.run,Selector.sample,actual,Candidate.signFor,leadingCode,Family.specialize]
  | linear p right =>
    cases right <;> simp [Selector.test,Selector.code,Expression.run,Selector.sample,Candidate.signFor,linearSign_actual α p _ h.1,
      specialize_derivative,leading_actual]
  | quadratic p s right =>
    cases right <;> simp [Selector.test,Selector.code,Expression.run,Selector.sample,Candidate.signFor,quadraticSign_actual,
      specialize_derivative,leading_actual]

structure Requirement where
  q : Family
  strict : Bool

noncomputable def Requirement.specialize (p : Requirement) (α : ℝ) : Atom := ⟨p.q.specialize α,p.strict⟩

/-- No root comparisons are performed here. A quadratic emits both choices of
the square root and both point/side instructions, even at double roots. -/
noncomputable def selectors (p : Family) : List Selector :=
  if p.a=0 then
    if p.b.coeff 0=0 then [] else [.linear p false,.linear p true]
  else [.quadratic p true false,.quadratic p true true,.quadratic p false false,.quadratic p false true]

noncomputable def emit (A : List Requirement) : List Selector :=
  .leftTail :: A.flatMap (fun p => selectors p.q)

theorem selector_bound (A : List Requirement) : (emit A).length ≤ 4*A.length+1 := by
  have h (q : Family) : (selectors q).length ≤ 4 := by unfold selectors; split_ifs <;> simp
  have hb : (A.flatMap (fun p => selectors p.q)).length ≤ 4*A.length := by
    induction A with
    | nil => simp
    | cons p tl ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have := h p.q
      omega
  simpa only [emit,List.length_cons,Nat.add_le_add_iff_right] using hb

private theorem selectors_specialize (p : Family) (α : ℝ) :
    (selectors p).map (fun s => s.sample α)=
      (p.specialize α).choices.flatMap (fun r => [.point r,Candidate.rightOf r]) := by
  by_cases ha : p.a=0
  · by_cases hb : p.b.coeff 0=0
    · simp [selectors,Quad.choices,Family.specialize,ha,hb,linear_coefficient α p ha]
    · simp [selectors,Quad.choices,Family.specialize,ha,hb,linear_coefficient α p ha,Selector.sample]
  · simp [selectors,Quad.choices,Family.specialize,ha,Selector.sample]

theorem emit_specialize (A : List Requirement) (α : ℝ) :
    (emit A).map (fun s => s.sample α)=candidates (A.map (fun p => p.specialize α)) := by
  have hb : (A.flatMap (fun p => selectors p.q)).map (fun s => s.sample α) =
      (sources (A.map (fun p => p.specialize α))).flatMap (fun r => [Candidate.point r,.rightOf r]) := by
    induction A with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.flatMap_cons,List.map_cons,List.map_append,selectors_specialize]
      change _=((p.q.specialize α).choices ++ sources (tl.map (fun p => p.specialize α))).flatMap (fun r => [Candidate.point r,.rightOf r])
      rw [List.flatMap_append,ih]
  exact congrArg (List.cons Candidate.leftTail) hb

noncomputable instance (s : Selector) (o : Oracle) : Decidable (s.guard o) := by
  cases s <;> unfold Selector.guard <;> infer_instance

def acceptBit (strict : Bool) : Sign → Bool
  | .neg => true
  | .zero => !strict
  | .pos => false

private theorem acceptBit_correct (b : Bool) (s : Sign) : acceptBit b s = true ↔ accepts b s := by
  cases b <;> cases s <;> simp [acceptBit,accepts]

/-- A deterministic finite Boolean selector over the supplied column-sign interface.
Its arithmetic inputs are the actual sign values of degree-at-most-four polynomials. -/
noncomputable def evaluate (A : List Requirement) (o : Oracle) : Bool :=
  (emit A).any fun s => decide (s.guard o) && A.all (fun p => acceptBit p.strict (s.test o p.q))

private theorem passes_correct (A : List Requirement) (s : Selector) (α : ℝ) :
    ((decide (s.guard (actual α)) && A.all (fun p => acceptBit p.strict (s.test (actual α) p.q)))=true) ↔
      success (A.map (fun p => p.specialize α)) (s.sample α) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,acceptBit_correct]
  constructor
  · rintro ⟨hg,ha⟩
    refine ⟨(guard_correct s α).mp hg,?_⟩
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact (test_correct s α hg p.q) ▸ ha p hp
  · rintro ⟨hg,ha⟩
    have he := (guard_correct s α).mpr hg
    refine ⟨he,fun p hp => ?_⟩
    rw [test_correct s α he]
    exact ha (p.specialize α) (List.mem_map_of_mem hp)

/-- Equality-complete specialization for every real parameter. The compiler emits
a fixed finite list over rational columns, and only the supplied signs vary with α. -/
theorem evaluate_iff (A : List Requirement) (α : ℝ) :
    evaluate A (actual α)=true ↔ ∃ z : ℝ, feasibleAt (A.map (fun p => p.specialize α)) z := by
  rw [fiber_iff,←emit_specialize]
  simp only [evaluate,List.any_eq_true,passes_correct,List.mem_map]
  constructor
  · rintro ⟨s,hs,hp⟩
    exact ⟨s.sample α,⟨s,hs,rfl⟩,hp⟩
  · rintro ⟨_,⟨s,hs,rfl⟩,hp⟩
    exact ⟨s,hs,hp⟩

noncomputable def Selector.guardColumns : Selector → List Column
  | .quadratic p _ _ => [deltaColumn p]
  | _ => []

/-- Full arithmetic interface for a search cell. Discriminant guards are included
even for an empty conjunction of atom tests at a selector. -/
noncomputable def queriedColumns (A : List Requirement) : List Column :=
  (emit A).flatMap fun s => s.guardColumns ++ A.flatMap (fun p => (s.code p.q).reads)

private theorem guard_congr (s : Selector) (o v : Oracle) (h : ∀ c∈s.guardColumns,o c=v c) :
    s.guard o ↔ s.guard v := by
  cases s with
  | leftTail => rfl
  | linear p side => rfl
  | quadratic p plus side =>
    change (p.a≠0 ∧ o (deltaColumn p)≠.neg) ↔ (p.a≠0 ∧ v (deltaColumn p)≠.neg)
    rw [h _ (by simp [Selector.guardColumns])]

/-- No sign outside the finite emitted column list can affect the Boolean result. -/
theorem evaluate_congr (A : List Requirement) (o v : Oracle) (h : ∀ c∈queriedColumns A,o c=v c) :
    evaluate A o=evaluate A v := by
  apply Bool.eq_iff_iff.mpr
  simp only [evaluate,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  have localEq (s) (hs : s∈emit A) :
      (s.guard o ∧ ∀ p∈A,acceptBit p.strict (s.test o p.q)=true) ↔
      (s.guard v ∧ ∀ p∈A,acceptBit p.strict (s.test v p.q)=true) := by
    have g := guard_congr s o v fun c hc => h c (List.mem_flatMap.mpr ⟨s,hs,List.mem_append_left _ hc⟩)
    have test (p) (hp : p∈A) : s.test o p.q=s.test v p.q :=
      (s.code p.q).run_congr o v fun c hc => h c (List.mem_flatMap.mpr
        ⟨s,hs,List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,hc⟩)⟩)
    constructor
    · rintro ⟨hg,hw⟩
      exact ⟨g.mp hg,fun p hp => test p hp ▸ hw p hp⟩
    · rintro ⟨hg,hw⟩
      exact ⟨g.mpr hg,fun p hp => (test p hp).symm ▸ hw p hp⟩
  constructor <;> rintro ⟨s,hs,hp⟩
  · exact ⟨s,hs,(localEq s hs).mp hp⟩
  · exact ⟨s,hs,(localEq s hs).mpr hp⟩

/-- Interface for an independently checked algebraic section or open sign cell. Only
agreement on emitted columns is required. This theorem makes one fibre decision. -/
theorem evaluate_iff_of_columns (A : List Requirement) (o : Oracle) (α : ℝ)
    (h : ∀ c∈queriedColumns A,o c=actual α c) :
    evaluate A o=true ↔ ∃ z : ℝ,feasibleAt (A.map (fun p => p.specialize α)) z := by
  rw [evaluate_congr A o (actual α) h,evaluate_iff]

private theorem flatMap_bound {T S : Type*} (f : T → List S) (k : ℕ) (bound : ∀ t,(f t).length≤k)
    (ts : List T) : (ts.flatMap f).length ≤ ts.length*k := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    simpa only [Nat.add_comm k] using Nat.add_le_add (bound t) ih

private theorem reads_bound (s : Selector) (q : Family) : (s.code q).reads.length ≤ 9 := by
  cases s with
  | leftTail => simp [Selector.code,Expression.reads,leadingCode]
  | linear p right => cases right <;> simp [Selector.code,Expression.reads,leadingCode,linearCode]
  | quadratic p plus right => cases right <;> simp [Selector.code,Expression.reads,leadingCode,quadCode]

/-- A raw occurrence budget before removing constants or sharing equal columns.
The bound charges one guard and at most nine sign occurrences per atom and selector. -/
theorem queriedColumns_bound (A : List Requirement) :
    (queriedColumns A).length ≤ (4*A.length+1)*(A.length*9+1) := by
  have cap (s : Selector) : (s.guardColumns++A.flatMap (fun p => (s.code p.q).reads)).length ≤ A.length*9+1 := by
    have guard : s.guardColumns.length≤1 := by cases s <;> simp [Selector.guardColumns]
    have atom := flatMap_bound (fun p : Requirement => (s.code p.q).reads) 9 (fun p => reads_bound s p.q) A
    rw [List.length_append]
    omega
  exact (flatMap_bound _ _ cap (emit A)).trans (Nat.mul_le_mul_right _ (selector_bound A))

/-- Canonical orientation is necessary when clearing denominators and primitive
content. A retained negative orientation flips the sign of the canonical column. -/
def reverseSign : Sign → Sign
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

theorem negative_sign (x : ℝ) : sgn (-x)=reverseSign (sgn x) := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [sgn_pos (neg_pos.mpr h),sgn_neg h]; rfl
  · simp [h,reverseSign]
  · rw [sgn_neg (neg_neg_of_pos h),sgn_pos h]; rfl

theorem oriented_column {raw canon : ℚ[X]} {k : ℚ} (hk : 0<k) (flip : Bool) (α : ℝ)
    (eqn : raw=C k*(if flip then -canon else canon)) :
    sgn (value α raw) = if flip then reverseSign (sgn (value α canon)) else sgn (value α canon) := by
  have pos : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
  cases flip <;> simp [eqn,sgn_scale pos,negative_sign]

/-! ## Quartic event columns can be necessary

Four admitted closed atoms impose z=α² and z²=1−α. Their contact parameter in
(0,1) is the reflection of a root of the irreducible Selmer polynomial X⁴−X−1.
A finite decision using only cubic rational column signs cannot isolate it.
-/

private noncomputable def graphRow (s : ℚ) : Family :=
  ⟨0,C s,C (-s)*X^2,by simp only [natDegree_C]; decide,
    (natDegree_C_mul_le ..).trans (by simp),by intro _; rw [coeff_C_zero]⟩

private noncomputable def curveRow (s : ℚ) : Family :=
  ⟨s,0,C s*(X-1),by simp,(natDegree_C_mul_le ..).trans (by compute_degree; decide),by simp⟩

noncomputable def isolatedContact : List Requirement :=
  [⟨graphRow 1,false⟩,⟨graphRow (-1),false⟩,⟨curveRow 1,false⟩,⟨curveRow (-1),false⟩]

theorem isolatedContact_at (α z : ℝ) :
    feasibleAt (isolatedContact.map (fun p => p.specialize α)) z ↔ z=α^2 ∧ z^2=1-α := by
  simp [feasibleAt,isolatedContact,Requirement.specialize,Family.specialize,graphRow,curveRow,Quad.eval,value]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem isolatedContact_result (α : ℝ) :
    evaluate isolatedContact (actual α)=true ↔ α^4+α-1=0 := by
  rw [evaluate_iff]
  simp_rw [isolatedContact_at]
  constructor
  · rintro ⟨_,rfl,h⟩
    nlinarith only [h]
  · intro h
    exact ⟨α^2,rfl,by nlinarith only [h]⟩

/-- No nonzero rational polynomial of degree at most three can label the isolated
contact section, including a reducible polynomial offered by a certificate. -/
theorem no_cubic_root {α : ℝ} (sectionEq : α^4+α-1=0)
    (p : ℚ[X]) (hp : p≠0) (d : p.natDegree≤3) : value α p≠0 := by
  intro h
  have ah : Polynomial.aeval α p=0 := h
  have root : Polynomial.aeval (-α) (X^4-X-1 : ℚ[X])=0 := by
    simp only [map_sub,map_pow,aeval_X,map_one]
    nlinarith only [sectionEq]
  have irr := X_pow_sub_X_sub_one_irreducible_rat (n:=4) (by decide)
  have mon : (X^4-X-1 : ℚ[X]).Monic := by monicity!
  have eqn := minpoly.eq_of_irreducible_of_monic irr root mon
  have zero : Polynomial.aeval (-α) (p.comp (-X))=0 := by simpa [aeval_comp] using ah
  have divides := minpoly.dvd ℚ (-α) zero
  rw [←eqn] at divides
  have hn := natDegree_le_of_dvd divides (mt comp_neg_X_eq_zero_iff.mp hp)
  have deg : (X^4-X-1 : ℚ[X]).natDegree=4 := by compute_degree!
  have upper : (p.comp (-X)).natDegree≤p.natDegree := natDegree_comp_le.trans (by simp)
  rw [deg] at hn
  omega

private theorem cubic_signs_stable (L : List ℚ[X]) {α : ℝ} (hs : α^4+α-1=0)
    (degrees : ∀ p∈L,p.natDegree≤3) :
    ∃ ε : ℝ,0<ε ∧ ∀ t,0<t → t<ε → L.map (fun p => sgn (value (α+t) p))=L.map (fun p => sgn (value α p)) := by
  induction L with
  | nil => exact ⟨1,by norm_num,by simp⟩
  | cons p tl ih =>
    obtain ⟨b,hb,htl⟩ := ih (fun q hq => degrees q (List.mem_cons_of_mem _ hq))
    have head : ∃ a : ℝ,0<a ∧ ∀ t,0<t → t<a → sgn (value (α+t) p)=sgn (value α p) := by
      by_cases hp : p=0
      · exact ⟨1,by norm_num,by simp [hp]⟩
      have cont : Continuous fun t : ℝ => value (α+t) p :=
        (p.continuous_eval₂ (Rat.castHom ℝ)).comp (continuous_const.add continuous_id)
      have hn := no_cubic_root hs p hp (degrees p List.mem_cons_self)
      simpa only [add_zero] using stable_at_zero (fun t => value (α+t) p) cont.continuousAt (by simpa using hn)
    obtain ⟨a,ha,hp⟩ := head
    exact ⟨min a b,lt_min ha hb,fun t ht hl => by
      simp only [List.map_cons,hp t ht (lt_min_iff.mp hl).1,htl t ht (lt_min_iff.mp hl).2]⟩

/-- Sharpness for arbitrary finite sign-vector decision rules, not just the
specific selector grammar. Constants and the zero polynomial are permitted. -/
theorem cubic_signs_incomplete (L : List ℚ[X]) (degrees : ∀ p∈L,p.natDegree≤3) (rule : List Sign → Prop) :
    ¬∀ α∈Set.Icc (0:ℝ) 1, rule (L.map (fun p => sgn (value α p))) ↔ evaluate isolatedContact (actual α)=true := by
  intro exactRule
  let f := fun α : ℝ => α^4+α-1
  obtain ⟨α,hα,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1)
    (f:=f) (by dsimp [f]; fun_prop) (show (0:ℝ)∈Set.Icc (f 0) (f 1) by norm_num [f])
  change α^4+α-1=0 at he
  have htop : α<1 := lt_of_le_of_ne hα.2 (by rintro rfl; norm_num at he)
  have hit := (exactRule α hα).mpr ((isolatedContact_result α).mpr he)
  obtain ⟨ε,hε,stable⟩ := cubic_signs_stable L he degrees
  let t := min ε (1-α)/2
  have ht : 0<t := by dsimp [t]; positivity
  have heps : t<ε := by dsimp [t]; linarith [min_le_left ε (1-α)]
  have hbox : α+t∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hα.1],by dsimp [t]; linarith [min_le_right ε (1-α)]⟩
  have same := stable t ht heps
  have other := (isolatedContact_result _).mp ((exactRule _ hbox).mp (same ▸ hit))
  have hpow := pow_le_pow_left₀ hα.1 (show α≤α+t by linarith) 4
  linarith

end Param

/-! ## Equality and sign controls -/

/-- A closed double root supplies an isolated feasible point. Its strict version
has no solution. Hence accepting only open interval witnesses loses a real answer. -/
theorem double_root_contact (r : ℝ) :
    let q : Quad := ⟨1,-2*r,r^2⟩
    (∀ z : ℝ, feasibleAt [⟨q,false⟩] z ↔ z=r) ∧
    (∀ z : ℝ, ¬feasibleAt [⟨q,true⟩] z) ∧
    ¬∃ a b : ℝ, a<b ∧ ∀ z∈Set.Ioo a b,feasibleAt [⟨q,false⟩] z := by
  let q : Quad := ⟨1,-2*r,r^2⟩
  have ev (z) : q.eval z=(z-r)^2 := by dsimp [q,Quad.eval]; ring
  have closed (z : ℝ) : feasibleAt [⟨q,false⟩] z ↔ z=r := by
    simp only [feasibleAt,List.mem_singleton,forall_eq,ev,Bool.false_eq_true,↓reduceIte]
    constructor
    · intro h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
    · rintro rfl; simp
  refine ⟨closed,?_,?_⟩
  · intro z
    change ¬feasibleAt [⟨q,true⟩] z
    simp only [feasibleAt,List.mem_singleton,forall_eq,↓reduceIte,ev]
    exact not_lt.mpr (sq_nonneg _)
  · rintro ⟨a,b,hab,h⟩
    obtain ⟨u,hau,hub⟩ := exists_between hab
    obtain ⟨v,huv,hvb⟩ := exists_between hub
    have hu := (closed u).mp (h u ⟨hau,hub⟩)
    have hv := (closed v).mp (h v ⟨hau.trans huv,hvb⟩)
    linarith

/-- The squared norm is zero for both sign choices, while the actual radical
is positive for one choice and exactly zero for the other. -/
theorem norm_only_control :
    (1:ℝ)^2-1^2*1=0 ∧ (1:ℝ)^2-(-1)^2*1=0 ∧
    sgn (1+1*Real.sqrt 1)=.pos ∧ sgn (1+(-1)*Real.sqrt 1)=.zero := by
  norm_num [sgn]

end Max.BranchHeatVirtualSubstitution
