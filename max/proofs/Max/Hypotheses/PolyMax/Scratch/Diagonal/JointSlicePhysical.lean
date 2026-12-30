import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceObserved
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceStatic
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStationary
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularPrice

/-! # Observations of true mixed Coulomb components

The population counts distinct original mixed components meeting
one spatial cell at the exact same physical load. Different times,
repeated intersections and excursions along the same component are
never separate contributors at an observation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSlicePhysical

open Set Electrostatics Conditioned JointWeakDeleteMerge JointWeakDeleteSpine
  JointWeakDeleteGeneric JointWeakDeleteTips JointMixedMinority JointMixedRegions
  JointMixedComponent JointMixedLocus JointMixedTube JointMixedRegularTest
  JointMixedTolerance JointMixedRegularPrice JointSliceCharge JointSliceChange
  JointSlicePanel
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n L k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {C : Block} {T : Finset Space} {F : Finset Block} {w : ℝ × Space}

def sets (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L : ℕ) (t : ℝ) :=
  near p (load q (merge q i j) t) (tol L)

def number (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L : ℕ) (F : Finset Block)
    (w : ℝ × Space) := population F id (sets p q i j L) w

omit [NeZero n] in
theorem data (r : Ready p q) (d : Directed q i j) (h : C ∈ mixed p q i j T) :
    IsCompact C ∧ IsPreconnected C ∧ (∃ x, (0,x) ∈ C) ∧
      ∀ z ∈ C, z.1 ∈ Ico (0:ℝ) 1 ∧ Equilibrium p (load q (merge q i j) z.1) z.2 := by
  obtain ⟨x,_,y,_,l,rfl⟩ := (member r d).mp h
  obtain ⟨cp,con⟩ := complete r d l.1
  refine ⟨cp,con.2,⟨x,seated l.1 _ _⟩,fun z hz => ?_⟩
  obtain ⟨lt,root⟩ := (exhausted r d l.1 (distinct l) ((link r d).mp l).2.2.2).2 z hz
  exact ⟨⟨(connectedComponentIn_subset _ _ hz).1.1,lt⟩,root⟩

omit [NeZero n] in
theorem live (r : Ready p q) (d : Directed q i j) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ a, load q (merge q i j) t a ≠ 0 := by
  rcases ht.1.eq_or_lt with e|pos
  · subst t
    exact ⟨i,by simpa [load] using r.prepared.active i⟩
  exact active (r.prepared.active i) d.ne _ ⟨pos,ht.2⟩

theorem hidden (r : Ready p q) (d : Directed q i j) (h : C ∈ mixed p q i j T)
    (quiet : ¬ Exposed p q i j (L+10) C) (hw : w ∈ C) :
    w.2 ∈ JointMixedStationary.small p (load q (merge q i j) w.1) L := by
  obtain ⟨ht,root⟩ := (data r d h).2.2.2 w hw
  have same : tol (L+10) = ((2:ℝ)^L)⁻¹/1024 := by
    rw [tol,pow_add,mul_inv]
    norm_num [div_eq_mul_inv]
  refine ⟨Resolution.Barrier.root_mem (live r d ht) root (by positivity),?_⟩
  rw [← same]
  exact lt_of_not_ge fun ge => quiet ⟨w,hw,ge⟩

theorem moving :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
      {T : Finset Space} {F : Finset Block} {L k : ℕ},
      Ready p q → Directed q i j → F ⊆ mixed p q i j T →
      (∀ C ∈ F, ¬ Exposed p q i j (L+10) C) →
      (∀ C ∈ F, ∃ w ∈ C, 0 < w.1 ∧ number p q i j L F w ≤ k) →
      F.card ≤ K*n^3*(L+1)^9*k := by
  obtain ⟨K,price⟩ := JointSliceObserved.price (α := Block) 1700002
  refine ⟨K,?_⟩
  intro n _ p q i j T F L k r d sub quiet few
  have moving := active (r.prepared.active i) d.ne
  have cert := JointMixedTube.detects (p := p) (aligned d) moving L
  have deg : 2*(JointMixedDetector.degree L + 2*2^turns L + 6)+2 ≤ 1700002*(L+1) := by
    unfold JointMixedDetector.degree
    have := allowed L
    omega
  have many : L+1 ≤ 2 * 2^turns L := by
    simpa only [turns,pow_succ'] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L+1)).le
  have info (A) (ha : A ∈ F) := data r d (sub ha)
  refine price (Y := sets p q i j L) (C := id) cert (fun _ hz => hz.1)
    (fun _ hz => (nested moving L hz).2) (fun _ hz => hz.2) deg (allowed L) many
    (fun A ha => (info A ha).1) (fun A ha => (info A ha).2.1)
    (fun A ha => (info A ha).2.2.1) ?_ ?_
  · exact fun A ha z hz => ⟨hz.2,hidden r d (sub ha) (quiet A ha) hz.1⟩
  intro A ha
  obtain ⟨z,hz,pos,small⟩ := few A ha
  exact ⟨z,hz,⟨pos,((info A ha).2.2.2 z hz).1.2⟩,small⟩

theorem starting :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
      {T : Finset Space} {F : Finset Block} {L k : ℕ},
      Ready p q → Directed q i j → F ⊆ mixed p q i j T →
      (∀ C ∈ F, ¬ Exposed p q i j (L+10) C) →
      (∀ C ∈ F, ∃ x, ((0:ℝ),x) ∈ C ∧ number p q i j L F (0,x) ≤ k) →
      F.card ≤ K*n*(L+1)^3*k := by
  obtain ⟨K,inv⟩ := JointMixedStationary.inventory
  refine ⟨K,?_⟩
  intro n _ p q i j T F L k r d sub quiet few
  let b := load q (merge q i j) 0
  have nz : ∃ a, b a ≠ 0 := live r d (left_mem_Ico.mpr zero_lt_one)
  have inc : JointMixedStationary.small p b L ⊆ sets p q i j L 0 := by
    rintro x ⟨⟨off,force⟩,det⟩
    have le := div_le_self (by positivity : 0 ≤ ((2:ℝ)^L)⁻¹) (by norm_num : (1:ℝ) ≤ 1024)
    exact ⟨⟨off,force.trans_le (mul_le_mul_of_nonneg_right le
      (Resolution.Component.scale_positive nz off).le)⟩,det.trans_le
        (mul_le_mul_of_nonneg_right le (pow_nonneg (slope_pos nz off).le _))⟩
  refine JointSliceStatic.count (T := F) (k := k) (t := 0) (Y := sets p q i j L)
    (A := JointMixedStationary.small p b L) (C := id) inc (inv (p := p) nz L) ?_
  intro A ha
  obtain ⟨x,hx,small⟩ := few A ha
  exact ⟨x,hidden (w := ((0:ℝ),x)) r d (sub ha) (quiet A ha) hx,hx,small⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSlicePhysical
