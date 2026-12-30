import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentGrid

/-! # Arbitrary occupied gap scales

For an n-site integer array, let D dyadic bands cover the gaps at the
selected roots. The coarse partition needs at most nD·2^(3(L+g+23))
cells at depth g and derivative threshold 2^(1−L). Empty bands have
no cost, even if the ratio between consecutive occupied radii is huge.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentShell

open Electrostatics LiftInteger BranchSpectrum SplitScale HeightMomentBox
open HeightMomentGrid Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n L g j b r h : ℕ} [NeZero n]
  {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {T : Finset Space}

theorem indexed (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (c : ι → Space) (R : ι → ℝ) (D : ι → ℕ)
    (select : ∀ x ∈ T, ∃ i, 0 < R i ∧
      dist x (c i) < 2*R i ∧ (2:ℝ)^(D i) * R i ≤ gap (sites a) x ∧
      ¬ Flat (sites a) (charges q) x (L+D i))
    (many : Fintype.card ι * 2^(3*(L+g+23)) ≤ 2^b)
    (fine : 2^j ≤ g) (price : n + Nat.clog 2 h + b ≤ 2*r+j) :
    T.card ≤ (18*n+87)*2^b + 2^(r+2*Nat.clog 2 n+17) := by
  classical
  rcases T.eq_empty_or_nonempty with eq|ne
  · simp [eq]
  let X := ι × Grid L g
  let ok (x : Space) (d : X) := 0 < R d.1 ∧ (2:ℝ)^(D d.1) * R d.1 ≤ gap (sites a) x ∧
    box (c d.1) (R d.1) d.2 x ∧ ¬ Flat (sites a) (charges q) x (L+D d.1)
  have assign (x) (hx : x ∈ T) : ∃ d, ok x d := by
    obtain ⟨i,pos,hit,low,strong⟩ := select x hx
    obtain ⟨w,place⟩ := HeightMomentGrid.find L g pos hit
    exact ⟨(i,w),pos,low,place,strong⟩
  obtain ⟨z,hz⟩ := ne
  let code (x) : X := if hx : x ∈ T then (assign x hx).choose else (assign z hz).choose
  have has (x) (hx : x ∈ T) : ok x (code x) := by
    simp only [code,dif_pos hx]
    exact (assign x hx).choose_spec
  have near' (x) (hx : x ∈ T) (y) (hy : y ∈ T) (eq : code x = code y) :
      near (sites a) x (L+D (code x).1) g y := by
    have one := has x hx
    rw [eq] at one ⊢
    exact HeightMomentGrid.discount one.1 one.2.2.1 (has y hy).2.2.1 one.2.1
  have small : (T.image code).card ≤ 2^b := by
    apply (card_le_univ _).trans
    rw [show Fintype.card X = Fintype.card ι * 2^(3*(L+g+23)) by
      simp [X,Grid,← pow_mul,Nat.mul_comm]]
    exact many
  have bd := HeightMomentCover.indexed H live reg (fun x => L+D (code x).1)
    (fun x hx => (has x hx).2.2.2) code near' small fine price
  exact bd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _)

theorem discount {D : ℕ} (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (strong : ∀ x ∈ T, ¬ Flat (sites a) (charges q) x (L+D))
    (c : ι → Space) (R : ι → ℝ)
    (select : ∀ x ∈ T, ∃ i, 0 < R i ∧
      dist x (c i) < 2*R i ∧ (2:ℝ)^D * R i ≤ gap (sites a) x)
    (many : Fintype.card ι * 2^(3*(L+g+23)) ≤ 2^b)
    (fine : 2^j ≤ g) (price : n + Nat.clog 2 h + b ≤ 2*r+j) :
    T.card ≤ (18*n+87)*2^b + 2^(r+2*Nat.clog 2 n+17) := by
  apply indexed H live reg c R (fun _ => D) _ many fine price
  intro x hx
  obtain ⟨i,pos,hit,low⟩ := select x hx
  exact ⟨i,pos,hit,low,strong x hx⟩

theorem chunks (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (strong : ∀ x ∈ T, ¬ Flat (sites a) (charges q) x L)
    (c : ι → Space) (R : ι → ℝ)
    (select : ∀ x ∈ T, ∃ i, 0 < R i ∧ dist x (c i) < 2*R i ∧ R i ≤ gap (sites a) x)
    (many : Fintype.card ι * 2^(3*(L+g+23)) ≤ 2^b)
    (fine : 2^j ≤ g) (price : n + Nat.clog 2 h + b ≤ 2*r+j) :
    T.card ≤ (18*n+87)*2^b + 2^(r+2*Nat.clog 2 n+17) := by
  apply discount (D := 0) H live reg strong c R _ many fine price
  simpa only [pow_zero,one_mul] using select

theorem count (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (strong : ∀ x ∈ T, ¬ Flat (sites a) (charges q) x L)
    (R : ι → ℝ)
    (select : ∀ x ∈ T, ∃ i, 0 < R i ∧ R i ≤ gap (sites a) x ∧ gap (sites a) x < 2*R i)
    (many : n * Fintype.card ι * 2^(3*(L+g+23)) ≤ 2^b)
    (fine : 2^j ≤ g) (price : n + Nat.clog 2 h + b ≤ 2*r+j) :
    T.card ≤ (18*n+87)*2^b + 2^(r+2*Nat.clog 2 n+17) := by
  apply chunks H live reg strong (fun i : Fin n × ι => sites a i.1) (fun i => R i.2) _
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using many) fine price
  intro x hx
  obtain ⟨i,pos,low,high⟩ := select x hx
  obtain ⟨k,_,hit⟩ := exists_mem_eq_inf' univ_nonempty (fun k => dist x (sites a k))
  exact ⟨(k,i),pos,hit ▸ high,low⟩

theorem bands {D : ℕ} (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (strong : ∀ x ∈ T, ¬ Flat (sites a) (charges q) x L)
    {δ : ℝ} (pos : 0 < δ)
    (range : ∀ x ∈ T, δ ≤ gap (sites a) x ∧ gap (sites a) x < 2^D * δ)
    (many : n * D * 2^(3*(L+g+23)) ≤ 2^b)
    (fine : 2^j ≤ g) (price : n + Nat.clog 2 h + b ≤ 2*r+j) :
    T.card ≤ (18*n+87)*2^b + 2^(r+2*Nat.clog 2 n+17) := by
  apply count H live reg strong (fun i : Fin D => 2^i.val * δ) _
    (by simpa only [Fintype.card_fin] using many) fine price
  intro x hx
  obtain ⟨low,high⟩ := range x hx
  obtain ⟨i,a,b⟩ := exists_nat_pow_near ((one_le_div pos).mpr low) (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ pos] at a
  rw [div_lt_iff₀ pos,pow_succ,mul_comm _ 2,mul_assoc] at b
  have lt : i < D := by
    by_contra! bad
    exact high.not_ge ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) bad) pos.le).trans a)
  exact ⟨⟨i,lt⟩,mul_pos (by positivity) pos,a,b⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentShell
