import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTests
import Max.Hypotheses.PolyMax.Resolution.BranchFlatPopulation

/-! # Distinct roots at the exact load, including singular times

Take one point per actual mixed component meeting the same spatial
cell. Two such points cannot coincide. Hence the ordinary spatial
cluster estimates apply to the entire moving component, with no
transversality to the time coordinate or lower bound on time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCluster

open Set Electrostatics Conditioned Resolution BranchPhysical
  JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine
  JointMixedMinority JointMixedRegions JointMixedRegularTest
  JointSlicePhysical JointSliceCost JointSliceTests
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n L k M a u d b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {F : Finset Block} {w : ℝ × Space} {C : Block}

theorem positions (r : Ready p q) (dir : Directed q i j) (sub : F ⊆ mixed p q i j T)
    (w : ℝ × Space) (L : ℕ) :
    ∃ Z : Finset Space, Z.card = number p q i j L F w ∧
      ∀ z ∈ Z, z ∈ connectedComponentIn (sets p q i j L w.1) w.2 ∧
        Equilibrium p (load q (merge q i j) w.1) z ∧ ∃ D ∈ F, (w.1,z) ∈ D := by
  let R := connectedComponentIn (sets p q i j L w.1) w.2
  let A := F.filter fun D => ∃ y ∈ R, (w.1,y) ∈ D
  have each (D : A) : ∃ y ∈ R, (w.1,y) ∈ D.val := (Finset.mem_filter.mp D.property).2
  choose z mem hit using each
  have inF (D : A) : D.val ∈ F := (Finset.mem_filter.mp D.property).1
  have fam (D : A) := (Finset.mem_filter.mp (sub (inF D))).1
  have inj : Function.Injective z := by
    intro D E eq
    exact Subtype.ext (shared (fam D) (fam E) (hit D) (eq.symm ▸ hit E))
  refine ⟨Finset.univ.image z,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
    rfl
  intro y hy
  obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨mem D,((data r dir (sub (inF D))).2.2.2 _ (hit D)).2,D.val,inF D,hit D⟩

theorem cluster_size (r : Ready p q) (dir : Directed q i j) (sub : F ⊆ mixed p q i j T)
    (w : ℝ × Space) (depth : 2^u ≤ L) :
    ↑(number p q i j L F w) ≤
      (cluster p (load q (merge q i j) w.1) w.2 u).encard := by
  obtain ⟨Z,sz,points⟩ := positions r dir sub w L
  rw [← sz,← encard_coe_eq_coe_finsetCard]
  apply encard_le_encard
  intro z hz
  obtain ⟨mem,root,_⟩ := points z hz
  refine ⟨connectedComponentIn_mono _ ?_ mem,root⟩
  rintro x ⟨⟨off,low⟩,_⟩
  have positive := (norm_nonneg _).trans_lt low
  have le : tol L ≤ Component.tau u :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) depth)
  exact ⟨off,low.trans_le (mul_le_mul_of_nonneg_right le
    (pos_of_mul_pos_right positive (pos L).le).le)⟩

theorem exceptional :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i j : Fin n} {T : Finset Space} {F : Finset Block} {C : Block}
      {L k d b : ℕ}, Ready p q → Directed q i j → F ⊆ mixed p q i j T → C ∈ F →
      Dense p q i j L k F C → b ≤ d → 3+b^3 ≤ k → 32*d+K ≤ L →
      ∀ w ∈ C, BranchFlatPopulation.Exceptional p (load q (merge q i j) w.1) w.2 b d := by
  obtain ⟨K,h⟩ := BranchFlatPopulation.crowded
  refine ⟨2*(K+2),?_⟩
  intro n _ p q i j T F C L k d b r dir sub mem dense cap size fine w hw
  let m := 16*d + K + 2
  let u := Nat.clog 2 m
  have low : m ≤ 2^u := Nat.le_pow_clog (by decide) _
  have high : 2^u ≤ L := by
    have ne : 1 < m := by unfold m; omega
    have up : 2^u.pred < m := Nat.pow_pred_clog_lt_self (by decide) ne
    have eu : 0 < u := by by_contra! z; rw [Nat.eq_zero_of_le_zero z] at low; omega
    have eq : 2^u = 2^u.pred * 2 := by
      rw [← pow_succ]
      exact congrArg (fun i : ℕ => 2^i) (Nat.succ_pred_eq_of_pos eu).symm
    unfold m at *
    omega
  obtain ⟨ht,root⟩ := (data r dir (sub mem)).2.2.2 w hw
  refine h (j := u) (live r dir ht) root cap (by unfold m at low; omega) ?_
  exact lt_of_lt_of_le (ENat.coe_lt_coe.mpr (size.trans_lt (dense.2 w hw)))
    (cluster_size r dir sub w high)

private theorem cap {a b : ℕ} (ok : 3*b ≤ 52-9*a) : 3+(n^b)^3 ≤ quota n a := by
  have h := Nat.pow_le_pow_right (NeZero.pos n) ok
  have pos := pow_pos (NeZero.pos n) (52-9*a)
  rw [← pow_mul,mul_comm b,quota]
  omega

/-- A single absolute multiplier in the price gives the two tests
at every point, with the time-dependent physical strengths. -/
theorem uniform :
    ∃ N : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i j : Fin n} {T : Finset Space} {F : Finset Block} {C : Block} {M : ℕ},
      Ready p q → Directed q i j → F ⊆ mixed p q i j T → C ∈ F → N ≤ M →
      Pass p q i j M F C → ∀ w ∈ C,
        let b := load q (merge q i j) w.1
        BranchFlatPopulation.Exceptional p b w.2 (n^4) (n^4) ∧
        BranchFlatPopulation.Exceptional p b w.2 (n^2) (n^5) := by
  obtain ⟨K,h⟩ := exceptional
  refine ⟨32+K,?_⟩
  intro n _ p q i j T F C M r dir sub mem fit pass w hw
  have fine (a) : 32*n^a+K ≤ bits M n a := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ fit)
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos n) _)) _
  exact ⟨h r dir sub mem (pass 4 (by decide)) le_rfl (cap (by decide)) (fine 4) w hw,
    h r dir sub mem (pass 5 le_rfl) (Nat.pow_le_pow_right (NeZero.pos n) (by decide))
      (cap (by decide)) (fine 5) w hw⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCluster
