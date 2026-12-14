import Navier.HangingFaceFluxSource.RT0Mesh.Words
import Navier.HangingFaceFluxSource.Precedence

/-! The loops and entry points of the captured RT₀ mesh kernel. Each scan has a loop invariant
over the leaves processed; certification and verification return a result on every certified
input and refuse with exactly the first failing check, stated by constructor order with
`Precedence.FirstByRank`. On 64 root leaves, which certification refuses, the verifier
overflows, so its totality needs certification. Certification decisions are independent of the
leaves at and above the length; on certified inputs, verifier decisions and numerators are also
independent of the request entries at and above the length. -/

open Aeneas Aeneas.Std Result ControlFlow WP

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Navier.HangingFaceFluxSource.RT0Mesh

open NavierRt0RepairSource

/-- The outcome of a scan for the first index below `len` that fails `P`. -/
def FirstFail (len : ℕ) (P : ℕ → Prop) : Option U16 → Prop
  | none => ∀ k < len, P k
  | some m => m.val < len ∧ ¬ P m.val ∧ ∀ k < m.val, P k

theorem cast_u16 (k : U16) : (UScalar.cast .Usize k).val = k.val := by simp

/-- A generated scan: check each index below `len` in order and stop at the first failure. -/
theorem scan_spec (len : U16) (P : ℕ → Prop) (check : Usize → Result Bool)
    (hcheck : ∀ i : Usize, i.val < len.val → check i ⦃ b => b = true ↔ P i.val ⦄) :
    loop (fun (k : U16) => (do
      if k < len then do
        let i ← lift (UScalar.cast .Usize k)
        let b ← check i
        if b then do
          let k1 ← k + 1#u16
          ok (cont k1)
        else ok (done (some k))
      else ok (done none) : Result (ControlFlow U16 (Option U16)))) 0#u16 ⦃ FirstFail len.val P ⦄ := by
  apply loop.spec_decr_nat (fun k : U16 => len.val - k.val)
    (fun k : U16 => k.val ≤ len.val ∧ ∀ j < k.val, P j)
  · intro k ⟨hk, hinv⟩
    by_cases hlt : k < len
    · have hlt' : k.val < len.val := by simpa using hlt
      simp only [hlt, ↓reduceIte, lift, bind_tc_ok]
      apply spec_bind (hcheck _ (by rw [cast_u16]; exact hlt'))
      intro b hb
      rw [cast_u16] at hb
      by_cases e : b = true
      · simp only [e, ↓reduceIte]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, fun j hj => ?_, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < k.val + 1) with h | h
        · exact hinv j h
        · exact h ▸ hb.1 e
      · simp only [e, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨hlt', fun h => e (hb.2 h), hinv⟩
    · have hge : len.val ≤ k.val := by simpa using hlt
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      intro j hj
      exact hinv j (by omega)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

theorem first_noncanonical_exterior_spec (input : Input) (r : Request)
    (hlen : input.len.val ≤ 64) :
    rt0_mesh.first_noncanonical_exterior input r ⦃
      FirstFail input.len.val (ExteriorCanonical input r) ⦄ :=
  scan_spec input.len _ (rt0_mesh.exterior_canonical input r)
    (fun i hi => exterior_canonical_spec input r i (by omega))

theorem first_inadmissible_spec (input : Input) (r : Request) (hlen : input.len.val ≤ 64)
    (hc : ∀ k < input.len.val, ∀ s, IndexOK (claimOf (leafAt input k).sides s)) :
    rt0_mesh.first_inadmissible input r ⦃ FirstFail input.len.val (Admitted input r) ⦄ :=
  scan_spec input.len _ (rt0_mesh.admitted input r)
    (fun i hi => admitted_spec input r i (by omega) (hc i.val hi))

theorem first_noncanonical_dual_spec (input : Input) (r : Request) (hlen : input.len.val ≤ 64)
    (hc : ∀ k < input.len.val, ∀ s, IndexOK (claimOf (leafAt input k).sides s)) :
    rt0_mesh.first_noncanonical_dual input r ⦃ FirstFail input.len.val (DualCanonical input r) ⦄ :=
  scan_spec input.len _ (rt0_mesh.dual_canonical input r)
    (fun i hi => dual_canonical_spec input r i (by omega) (hc i.val hi))

/-- Every leaf below `len` has level at most the depth and lies in the unit square. -/
def RangeOK (input : Input) : Prop :=
  ∀ k < input.len.val, InRange input.depth.val (cellOf (leafAt input k).cell)

theorem first_out_of_range_spec (input : Input) (hlen : input.len.val ≤ 64)
    (hd : input.depth.val ≤ 11) :
    rt0_mesh.first_out_of_range input ⦃ FirstFail input.len.val
      (fun k => InRange input.depth.val (cellOf (leafAt input k).cell)) ⦄ := by
  unfold rt0_mesh.first_out_of_range rt0_mesh.first_out_of_range_loop
  apply loop.spec_decr_nat (fun k : U16 => input.len.val - k.val)
    (fun k : U16 => k.val ≤ input.len.val ∧
      ∀ j < k.val, InRange input.depth.val (cellOf (leafAt input j).cell))
  · intro k ⟨hk, hinv⟩
    unfold rt0_mesh.first_out_of_range_loop.body
    by_cases hlt : k < input.len
    · have hlt' : k.val < input.len.val := by simpa using hlt
      simp only [hlt, ↓reduceIte, lift, bind_tc_ok]
      rw [read input.leaves (UScalar.cast .Usize k) (by rw [cast_u16]; simp; omega), cast_u16]
      simp only [bind_tc_ok, cell_in_range_eq _ _ hd]
      by_cases e : InRange input.depth.val (cellOf (input.leaves.val[k.val]!).cell)
      · simp only [e, decide_true, ↓reduceIte]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, fun j hj => ?_, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < k.val + 1) with h | h
        · exact hinv j h
        · exact h ▸ e
      · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨hlt', e, hinv⟩
    · have hge : input.len.val ≤ k.val := by simpa using hlt
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      intro j hj
      exact hinv j (by omega)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- The outcome of the claim scan: none, or the first leaf with a failing side and its first
failing side. -/
def FirstBadClaim (input : Input) : Option (U16 × Side) → Prop
  | none => ∀ k < input.len.val, ∀ s, SideValid input k s
  | some (m, s) => m.val < input.len.val ∧ ¬ SideValid input m.val s ∧
      (∀ t, rank t < rank s → SideValid input m.val t) ∧
      ∀ k < m.val, ∀ t, SideValid input k t

theorem first_bad_claim_spec (input : Input) (hlen : input.len.val ≤ 64)
    (hr : ∀ k < input.len.val, InRange 11 (cellOf (leafAt input k).cell)) :
    rt0_mesh.first_bad_claim input ⦃ FirstBadClaim input ⦄ := by
  unfold rt0_mesh.first_bad_claim rt0_mesh.first_bad_claim_loop
  apply loop.spec_decr_nat (fun k : U16 => input.len.val - k.val)
    (fun k : U16 => k.val ≤ input.len.val ∧ ∀ j < k.val, ∀ s, SideValid input j s)
  · intro k ⟨hk, hinv⟩
    unfold rt0_mesh.first_bad_claim_loop.body
    by_cases hlt : k < input.len
    · have hlt' : k.val < input.len.val := by simpa using hlt
      simp only [hlt, ↓reduceIte, lift, bind_tc_ok]
      apply spec_bind (first_bad_side_spec input (UScalar.cast .Usize k)
        (by rw [cast_u16]; omega) hlen (by rw [cast_u16]; exact hr k.val hlt'))
      intro o ho
      rw [cast_u16] at ho
      rcases o with _ | s
      · simp only
        step as ⟨k1, hk1⟩
        refine ⟨by omega, fun j hj => ?_, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < k.val + 1) with h | h
        · exact hinv j h
        · exact h ▸ ho
      · simp only [WP.spec_ok]
        exact ⟨hlt', ho.1, ho.2, hinv⟩
    · have hge : input.len.val ≤ k.val := by simpa using hlt
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      intro j hj
      exact hinv j (by omega)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- The leaf areas below `len` in units of `4^-D`. -/
def areaOf (input : Input) : ℕ :=
  ∑ k ∈ Finset.range input.len.val, 4 ^ (input.depth.val - (leafAt input k).cell.level.val)

theorem area_spec (input : Input) (hlen : input.len.val ≤ 64) (hd : input.depth.val ≤ 11)
    (hl : ∀ k < input.len.val, (leafAt input k).cell.level.val ≤ input.depth.val) :
    rt0_mesh.area input ⦃ a => a.val = areaOf input ⦄ := by
  unfold rt0_mesh.area rt0_mesh.area_loop
  apply loop.spec_decr_nat (fun p : U64 × U16 => input.len.val - p.2.val)
    (fun p : U64 × U16 => p.2.val ≤ input.len.val ∧
      p.1.val = ∑ j ∈ Finset.range p.2.val, 4 ^ (input.depth.val - (leafAt input j).cell.level.val))
  · rintro ⟨a, k⟩ ⟨hk, ha⟩
    dsimp only at hk ha ⊢
    unfold rt0_mesh.area_loop.body
    by_cases hlt : k < input.len
    · have hlt' : k.val < input.len.val := by simpa using hlt
      simp only [hlt, ↓reduceIte, lift, bind_tc_ok]
      apply spec_bind (leaf_area_spec input (UScalar.cast .Usize k) (by rw [cast_u16]; omega) hd
        (by rw [cast_u16]; exact hl k.val hlt'))
      intro x hx
      rw [cast_u16] at hx
      have hsum : ∑ j ∈ Finset.range k.val, 4 ^ (input.depth.val - (leafAt input j).cell.level.val)
          ≤ k.val * 4 ^ 11 := by
        calc _ ≤ ∑ _j ∈ Finset.range k.val, 4 ^ 11 := Finset.sum_le_sum fun j hj => by
              simp only [Finset.mem_range] at hj
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = k.val * 4 ^ 11 := by simp
      have hx' : x.val ≤ 4 ^ 11 := by rw [hx]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      step as ⟨a1, ha1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ha1, ha, hx, hk1, Finset.sum_range_succ]
    · have hge : input.len.val ≤ k.val := by simpa using hlt
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [ha, show k.val = input.len.val by omega]
      rfl
  · exact ⟨by simp, by simp⟩

def energySum (input : Input) (r : Request) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, energyOf input r k

def gapSum (input : Input) (r : Request) (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, gapOf input r k

/-- The largest leaf energy at depth at most 11. -/
abbrev energyCap : ℤ := 288 * wordSpan ^ 2 * 4 ^ 11

/-- The largest leaf gap within the guard at depth at most 11. -/
abbrev gapCap : ℤ := 6 * (103079215104 * 2 ^ 11) ^ 2

theorem energyOf_cap (input : Input) (r : Request) (k : ℕ) (hd : input.depth.val ≤ 11) :
    0 ≤ energyOf input r k ∧ energyOf input r k ≤ energyCap := by
  obtain ⟨h0, h1⟩ := energyOf_bounds input r k
  refine ⟨h0, h1.trans ?_⟩
  have : (4 : ℤ) ^ heightOf input k ≤ 4 ^ 11 :=
    pow_le_pow_right₀ (by norm_num) (by unfold heightOf; omega)
  unfold energyCap
  nlinarith [sq_nonneg wordSpan]

theorem gapOf_cap (input : Input) (r : Request) (k : ℕ) (hd : input.depth.val ≤ 11)
    (hg : InGuard input r k) : 0 ≤ gapOf input r k ∧ gapOf input r k ≤ gapCap := by
  obtain ⟨h0, h1⟩ := gapOf_bounds input r k hg
  refine ⟨h0, h1.trans ?_⟩
  have hp : (2 : ℤ) ^ heightOf input k ≤ 2 ^ 11 :=
    pow_le_pow_right₀ (by norm_num) (by unfold heightOf; omega)
  have hq : 0 ≤ (2 : ℤ) ^ heightOf input k := by positivity
  unfold gapCap guardOf
  nlinarith

theorem sum_cap {f : ℕ → ℤ} {c : ℤ} (n : ℕ) (h : ∀ k < n, 0 ≤ f k ∧ f k ≤ c) :
    0 ≤ ∑ k ∈ Finset.range n, f k ∧ ∑ k ∈ Finset.range n, f k ≤ n * c := by
  constructor
  · exact Finset.sum_nonneg fun k hk => (h k (Finset.mem_range.mp hk)).1
  · calc _ ≤ ∑ _k ∈ Finset.range n, c :=
          Finset.sum_le_sum fun k hk => (h k (Finset.mem_range.mp hk)).2
      _ = n * c := by simp

theorem sums_spec (input : Input) (r : Request) (hlen : input.len.val ≤ 64)
    (hd : input.depth.val ≤ 11)
    (hl : ∀ k < input.len.val, (leafAt input k).cell.level.val ≤ input.depth.val)
    (hc : ∀ k < input.len.val, ∀ s, IndexOK (claimOf (leafAt input k).sides s)) :
    rt0_mesh.sums input r ⦃ res => match res with
      | .Ok (e, g) => (∀ k < input.len.val, InGuard input r k) ∧
          e.val = energySum input r input.len.val ∧ g.val = gapSum input r input.len.val
      | .Err m => FirstFail input.len.val (InGuard input r) (some m) ⦄ := by
  unfold rt0_mesh.sums rt0_mesh.sums_loop
  apply loop.spec_decr_nat (fun p : I128 × I128 × U16 => input.len.val - p.2.2.val)
    (fun p : I128 × I128 × U16 => p.2.2.val ≤ input.len.val ∧
      (∀ j < p.2.2.val, InGuard input r j) ∧
      p.1.val = energySum input r p.2.2.val ∧ p.2.1.val = gapSum input r p.2.2.val)
  · rintro ⟨e, g, k⟩ ⟨hk, hg, he, hgs⟩
    dsimp only at hk hg he hgs ⊢
    unfold rt0_mesh.sums_loop.body
    by_cases hlt : k < input.len
    · have hlt' : k.val < input.len.val := by simpa using hlt
      simp only [hlt, ↓reduceIte, lift, bind_tc_ok]
      apply spec_bind (leaf_terms_spec input r (UScalar.cast .Usize k) (by rw [cast_u16]; omega)
        hd (by rw [cast_u16]; exact hl k.val hlt') (by rw [cast_u16]; exact hc k.val hlt'))
      intro o ho
      rw [cast_u16] at ho
      rcases o with _ | ⟨x, y⟩
      · simp only [WP.spec_ok]
        exact ⟨hlt', ho, hg⟩
      · obtain ⟨hin, hx, hy⟩ := ho
        simp only
        have ce := sum_cap k.val (fun j _ => energyOf_cap input r j hd)
        have cg := sum_cap k.val (fun j hj => gapOf_cap input r j hd (hg j hj))
        have cx := energyOf_cap input r k.val hd
        have cy := gapOf_cap input r k.val hd hin
        rw [← energySum, ← he] at ce
        rw [← gapSum, ← hgs] at cg
        rw [← hx] at cx
        rw [← hy] at cy
        have hk64 : (k.val : ℤ) ≤ 63 := by omega
        have bE : (k.val : ℤ) * energyCap ≤ 63 * energyCap :=
          mul_le_mul_of_nonneg_right hk64 (by unfold energyCap; positivity)
        have bG : (k.val : ℤ) * gapCap ≤ 63 * gapCap :=
          mul_le_mul_of_nonneg_right hk64 (by unfold gapCap; positivity)
        simp only [energyCap, gapCap, wordSpan] at ce cg cx cy bE bG
        step as ⟨e1, he1⟩
        step as ⟨g1, hg1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, fun j hj => ?_, ?_, ?_, by omega⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < k.val + 1) with h | h
          · exact hg j h
          · exact h ▸ hin
        · rw [he1, hk1, energySum, Finset.sum_range_succ, he, hx]; rfl
        · rw [hg1, hk1, gapSum, Finset.sum_range_succ, hgs, hy]; rfl
    · have hge : input.len.val ≤ k.val := by simpa using hlt
      have hkl : k.val = input.len.val := by omega
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨fun j hj => hg j (by omega), by rw [he, hkl], by rw [hgs, hkl]⟩
  · exact ⟨by simp, fun j hj => by simp at hj, by simp [energySum], by simp [gapSum]⟩

/-! ## Certification -/

/-- Every side claim of every leaf below `len` holds. -/
def ClaimsOK (input : Input) : Prop := ∀ k < input.len.val, ∀ s, SideValid input k s

/-- The checks of `certify_rt0_quadtree`, in order. -/
structure Certified (input : Input) : Prop where
  capacity : input.len.val ≤ 64
  depth : input.depth.val ≤ 11
  range : RangeOK input
  claims : ClaimsOK input
  area : areaOf input = 4 ^ input.depth.val

/-- The refusal named for an input, in the order of the checks. -/
def MeshRefusal (input : Input) : rt0_mesh.Rt0MeshRefusal → Prop
  | .OverCapacity => 64 < input.len.val
  | .Depth => input.len.val ≤ 64 ∧ 11 < input.depth.val
  | .CellRange m => input.len.val ≤ 64 ∧ input.depth.val ≤ 11 ∧
      FirstFail input.len.val (fun k => InRange input.depth.val (cellOf (leafAt input k).cell))
        (some m)
  | .SideClaim m s => input.len.val ≤ 64 ∧ input.depth.val ≤ 11 ∧ RangeOK input ∧
      FirstBadClaim input (some (m, s))
  | .AreaMismatch => input.len.val ≤ 64 ∧ input.depth.val ≤ 11 ∧ RangeOK input ∧
      ClaimsOK input ∧ areaOf input ≠ 4 ^ input.depth.val

theorem range_11 {input : Input} (hd : input.depth.val ≤ 11) (hr : RangeOK input) :
    ∀ k < input.len.val, InRange 11 (cellOf (leafAt input k).cell) := by
  intro k hk
  obtain ⟨h1, h2, h3⟩ := hr k hk
  exact ⟨by omega, h2, h3⟩

theorem certify_spec (input : Input) :
    rt0_mesh.certify_rt0_quadtree input ⦃ r => match r with
      | .Ok mesh => mesh.input = input ∧ Certified input
      | .Err e => MeshRefusal input e ⦄ := by
  unfold rt0_mesh.certify_rt0_quadtree
  simp only [lift, bind_tc_ok]
  have hcap : rt0_mesh.RT0_MESH_CAPACITY.val = 64 := by simp [rt0_mesh.RT0_MESH_CAPACITY]
  have hmax : rt0_mesh.RT0_MESH_MAX_DEPTH.val = 11 := by simp [rt0_mesh.RT0_MESH_MAX_DEPTH]
  by_cases h1 : UScalar.cast .Usize input.len > rt0_mesh.RT0_MESH_CAPACITY
  · simp only [h1, ↓reduceIte, WP.spec_ok, MeshRefusal]
    simpa [hcap] using h1
  simp only [h1, ↓reduceIte]
  have hlen : input.len.val ≤ 64 := by simp [hcap] at h1; omega
  by_cases h2 : input.depth > rt0_mesh.RT0_MESH_MAX_DEPTH
  · simp only [h2, ↓reduceIte, WP.spec_ok, MeshRefusal]
    exact ⟨hlen, by simpa [hmax] using h2⟩
  simp only [h2, ↓reduceIte]
  have hd : input.depth.val ≤ 11 := by simp [hmax] at h2; omega
  apply spec_bind (first_out_of_range_spec input hlen hd)
  intro o ho
  rcases o with _ | m
  swap
  · simp only [MeshRefusal]
    exact ⟨hlen, hd, ho⟩
  have hr : RangeOK input := ho
  simp only
  apply spec_bind (first_bad_claim_spec input hlen (range_11 hd hr))
  intro o1 ho1
  rcases o1 with _ | ⟨m, s⟩
  swap
  · simp only [MeshRefusal]
    exact ⟨hlen, hd, hr, ho1⟩
  have hcl : ClaimsOK input := ho1
  simp only
  apply spec_bind (area_spec input hlen hd (fun k hk => (hr k hk).1))
  intro ar har
  step as ⟨twice, htwice⟩
  have hc : (UScalar.cast .Usize twice).val = twice.val := by simp
  rw [read rt0_mesh.POW2 (UScalar.cast .Usize twice) (by rw [hc]; simp; omega), hc]
  simp only [bind_tc_ok]
  have hp := pow2_table twice.val (by omega)
  have hfour : rt0_mesh.POW2.val[twice.val]!.val = 4 ^ input.depth.val := by
    rw [hp, htwice, pow_mul]; norm_num
  by_cases h3 : ar = rt0_mesh.POW2.val[twice.val]!
  · have hne : ¬ (ar != rt0_mesh.POW2.val[twice.val]!) = true := by simp [h3]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨by trivial, hlen, hd, hr, hcl, ?_⟩
    rw [← har, h3, hfour]
  · have hne : (ar != rt0_mesh.POW2.val[twice.val]!) = true := by simpa using h3
    simp only [hne, ↓reduceIte, WP.spec_ok, MeshRefusal]
    refine ⟨hlen, hd, hr, hcl, fun h => h3 ?_⟩
    apply UScalar.eq_imp
    rw [har, h, hfour]

theorem firstFail_unique {len : ℕ} {P : ℕ → Prop} {m m' : U16}
    (h : FirstFail len P (some m)) (h' : FirstFail len P (some m')) : m = m' := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨-, h2', h3'⟩ := h'
  apply UScalar.eq_imp
  rcases lt_trichotomy m.val m'.val with hl | he | hg
  · exact absurd (h3' _ hl) h2
  · exact he
  · exact absurd (h3 _ hg) h2'

theorem firstBadClaim_unique {input : Input} {m m' : U16} {s s' : Side}
    (h : FirstBadClaim input (some (m, s))) (h' : FirstBadClaim input (some (m', s'))) :
    m = m' ∧ s = s' := by
  obtain ⟨-, h2, h3, h4⟩ := h
  obtain ⟨-, h2', h3', h4'⟩ := h'
  have hm : m.val = m'.val := by
    rcases lt_trichotomy m.val m'.val with hl | he | hg
    · exact absurd (h4' _ hl s) h2
    · exact he
    · exact absurd (h4 _ hg s') h2'
  refine ⟨UScalar.eq_imp _ _ hm, ?_⟩
  rw [hm] at h2 h3
  rcases lt_trichotomy (rank s) (rank s') with hl | he | hg
  · exact absurd (h3' _ hl) h2
  · rcases s with _ | _ | _ | _ <;> rcases s' with _ | _ | _ | _ <;> simp_all [rank]
  · exact absurd (h3 _ hg) h2'

/-- At most one refusal is named for an input, and a named refusal excludes certification. -/
theorem meshRefusal_unique {input : Input} {e e' : rt0_mesh.Rt0MeshRefusal}
    (h : MeshRefusal input e) (h' : MeshRefusal input e') : e = e' := by
  rcases e with _ | _ | m | ⟨m, s⟩ | _ <;> rcases e' with _ | _ | m' | ⟨m', s'⟩ | _ <;>
    simp only [MeshRefusal] at h h'
  all_goals first
    | rfl
    | omega
    | (exfalso; obtain ⟨-, -, ⟨hm, hn, -⟩⟩ := h; exact hn (h'.2.2.1 _ hm))
    | (exfalso; obtain ⟨-, -, ⟨hm, hn, -⟩⟩ := h'; exact hn (h.2.2.1 _ hm))
    | (exfalso; obtain ⟨-, -, -, ⟨hm, hn, -⟩⟩ := h; exact hn (h'.2.2.2.1 _ hm _))
    | (exfalso; obtain ⟨-, -, -, ⟨hm, hn, -⟩⟩ := h'; exact hn (h.2.2.2.1 _ hm _))
    | (rw [firstFail_unique h.2.2 h'.2.2])
    | (obtain ⟨e1, e2⟩ := firstBadClaim_unique h.2.2.2 h'.2.2.2; rw [e1, e2])

theorem not_certified_of_refusal {input : Input} {e : rt0_mesh.Rt0MeshRefusal}
    (h : MeshRefusal input e) : ¬ Certified input := by
  intro c
  rcases e with _ | _ | m | ⟨m, s⟩ | _ <;> simp only [MeshRefusal] at h
  · exact absurd c.capacity (by omega)
  · exact absurd c.depth (by omega)
  · exact h.2.2.2.1 (c.range _ h.2.2.1)
  · exact h.2.2.2.2.1 (c.claims _ h.2.2.2.1 _)
  · exact h.2.2.2.2 c.area

theorem certify_total (input : Input) : ∃ r, rt0_mesh.certify_rt0_quadtree input = ok r := by
  obtain ⟨r, hr, -⟩ := spec_imp_exists (certify_spec input)
  exact ⟨r, hr⟩

theorem certify_refusal_iff (input : Input) (e : rt0_mesh.Rt0MeshRefusal) :
    rt0_mesh.certify_rt0_quadtree input = ok (.Err e) ↔ MeshRefusal input e := by
  obtain ⟨r, hr, post⟩ := spec_imp_exists (certify_spec input)
  rw [hr]
  constructor
  · intro h
    simp only [ok.injEq] at h
    rw [h] at post
    exact post
  · intro h
    rcases r with mesh | e'
    · exact absurd post.2 (not_certified_of_refusal h)
    · rw [meshRefusal_unique post h]

theorem certify_accepts_iff (input : Input) (mesh : rt0_mesh.Rt0Quadtree) :
    rt0_mesh.certify_rt0_quadtree input = ok (.Ok mesh) ↔ mesh.input = input ∧ Certified input := by
  obtain ⟨r, hr, post⟩ := spec_imp_exists (certify_spec input)
  rw [hr]
  constructor
  · intro h
    simp only [ok.injEq] at h
    rw [h] at post
    exact post
  · intro ⟨hm, hc⟩
    rcases r with mesh' | e
    · obtain ⟨hm', -⟩ := post
      have : mesh' = mesh := by cases mesh; cases mesh'; simp_all
      rw [this]
    · exact absurd hc (not_certified_of_refusal post)

/-! ## Verification -/

theorem index_ok_of_valid {input : Input} {k : ℕ} {s : Side} (hlen : input.len.val ≤ 64)
    (h : SideValid input k s) : IndexOK (claimOf (leafAt input k).sides s) := by
  unfold SideValid at h
  generalize claimOf (leafAt input k).sides s = c at h ⊢
  rcases c with _ | m | m | ⟨f, g⟩ <;> simp only [ClaimHolds, IndexOK] at h ⊢
  · obtain ⟨B, -, hm, -⟩ := h; omega
  · obtain ⟨B, -, -, hm, -⟩ := h; omega
  · obtain ⟨B, -, ⟨hf, -⟩, ⟨hg, -⟩⟩ := h; omega

def ExtOK (input : Input) (r : Request) : Prop :=
  ∀ k < input.len.val, ExteriorCanonical input r k
def AdmOK (input : Input) (r : Request) : Prop := ∀ k < input.len.val, Admitted input r k
def DualOK (input : Input) (r : Request) : Prop := ∀ k < input.len.val, DualCanonical input r k
def GuardOK (input : Input) (r : Request) : Prop := ∀ k < input.len.val, InGuard input r k

/-- Energy minus gap clipped at zero. -/
def lowerOf (input : Input) (r : Request) : ℤ :=
  max 0 (energySum input r input.len.val - gapSum input r input.len.val)

/-- The budget test of `verify_rt0_gap` over the exact sums. -/
def BudgetOK (input : Input) (r : Request) : Prop :=
  match r.budget with
  | .Excess cap => gapSum input r input.len.val ≤ cap.val
  | .Relative f => energySum input r input.len.val * 256 ^ 2 ≤ (f.val : ℤ) ^ 2 * lowerOf input r

/-- The refusal named for a request on a certified mesh, in the order of the checks. -/
def GapRefusal (input : Input) (r : Request) : rt0_mesh.Rt0GapRefusal → Prop
  | .NoncanonicalExterior m => FirstFail input.len.val (ExteriorCanonical input r) (some m)
  | .Inadmissible m => ExtOK input r ∧ FirstFail input.len.val (Admitted input r) (some m)
  | .NoncanonicalDual m => ExtOK input r ∧ AdmOK input r ∧
      FirstFail input.len.val (DualCanonical input r) (some m)
  | .ResidualRange m => ExtOK input r ∧ AdmOK input r ∧ DualOK input r ∧
      FirstFail input.len.val (InGuard input r) (some m)
  | .OverExcessBudget => ExtOK input r ∧ AdmOK input r ∧ DualOK input r ∧ GuardOK input r ∧
      ∃ cap, r.budget = .Excess cap ∧ (cap.val : ℤ) < gapSum input r input.len.val
  | .InsufficientRelativeEvidence => ExtOK input r ∧ AdmOK input r ∧ DualOK input r ∧
      GuardOK input r ∧ ∃ f, r.budget = .Relative f ∧
        (f.val : ℤ) ^ 2 * lowerOf input r < energySum input r input.len.val * 256 ^ 2

def GapAccepts (input : Input) (r : Request) : Prop :=
  ExtOK input r ∧ AdmOK input r ∧ DualOK input r ∧ GuardOK input r ∧ BudgetOK input r

/-- On a tiling-sized leaf list the energy is at most `288 (2^32 − 1)²` times the area. -/
theorem energySum_le_area (input : Input) (r : Request) :
    energySum input r input.len.val ≤ 288 * wordSpan ^ 2 * (areaOf input : ℤ) := by
  unfold energySum areaOf
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (energyOf_bounds input r k).2

theorem factor_scale_val : (UScalar.hcast .I128 leaf.RT0_FACTOR_SCALE).val = 256 := by
  rw [widen_u16]; simp [leaf.RT0_FACTOR_SCALE]

/-- The clipped lower bound `max 0 (e − g)` of the relative test, for nonnegative sums. -/
theorem lower_spec (e g : I128) (_he : 0 ≤ e.val) (hg : 0 ≤ g.val) :
    (if e > g then e - g else ok 0#i128) ⦃ lo => lo.val = max 0 (e.val - g.val) ⦄ := by
  by_cases hgt : e > g
  · have hgt' : g.val < e.val := by simpa using hgt
    simp only [hgt, ↓reduceIte]
    have hb := e.hBounds
    step as ⟨lo, hlo⟩
    rw [hlo]; exact (max_eq_right (by omega)).symm
  · have hle : e.val ≤ g.val := by simpa using hgt
    simp only [hgt, ↓reduceIte, WP.spec_ok]
    simp; omega

theorem verify_spec (mesh : rt0_mesh.Rt0Quadtree) (r : Request) (hc : Certified mesh.input) :
    rt0_mesh.verify_rt0_gap mesh r ⦃ res => match res with
      | .Ok cert => cert.mesh = mesh ∧ cert.request = r ∧ GapAccepts mesh.input r ∧
          (cert.energy_numerator.val : ℤ) = energySum mesh.input r mesh.input.len.val ∧
          (cert.gap_numerator.val : ℤ) = gapSum mesh.input r mesh.input.len.val
      | .Err e => GapRefusal mesh.input r e ⦄ := by
  have hlen := hc.capacity
  have hd := hc.depth
  have hidx : ∀ k < mesh.input.len.val, ∀ s, IndexOK (claimOf (leafAt mesh.input k).sides s) :=
    fun k hk s => index_ok_of_valid hlen (hc.claims k hk s)
  have hl : ∀ k < mesh.input.len.val, (leafAt mesh.input k).cell.level.val ≤ mesh.input.depth.val :=
    fun k hk => (hc.range k hk).1
  unfold rt0_mesh.verify_rt0_gap
  apply spec_bind (first_noncanonical_exterior_spec mesh.input r hlen)
  intro o ho
  rcases o with _ | m
  swap
  · exact ho
  have hext : ExtOK mesh.input r := ho
  simp only
  apply spec_bind (first_inadmissible_spec mesh.input r hlen hidx)
  intro o1 ho1
  rcases o1 with _ | m
  swap
  · exact ⟨hext, ho1⟩
  have hadm : AdmOK mesh.input r := ho1
  simp only
  apply spec_bind (first_noncanonical_dual_spec mesh.input r hlen hidx)
  intro o2 ho2
  rcases o2 with _ | m
  swap
  · exact ⟨hext, hadm, ho2⟩
  have hdual : DualOK mesh.input r := ho2
  simp only
  apply spec_bind (sums_spec mesh.input r hlen hd hl hidx)
  intro res hres
  rcases res with ⟨e, g⟩ | m
  swap
  · exact ⟨hext, hadm, hdual, hres⟩
  obtain ⟨hguard, he, hg⟩ := hres
  dsimp only
  -- Both sums are nonnegative; on a certified mesh the energy is at most the cap.
  have ce := sum_cap mesh.input.len.val (fun j _ => energyOf_cap mesh.input r j hd)
  have cg := sum_cap mesh.input.len.val (fun j hj => gapOf_cap mesh.input r j hd (hguard j hj))
  rw [← energySum] at ce
  rw [← gapSum] at cg
  have harea := energySum_le_area mesh.input r
  rw [hc.area] at harea
  have h4 : ((4 ^ mesh.input.depth.val : ℕ) : ℤ) ≤ 4 ^ 11 := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hd
  have eCap : energySum mesh.input r mesh.input.len.val ≤ energyCap := by
    unfold energyCap
    nlinarith [sq_nonneg wordSpan]
  have e0 : 0 ≤ e.val := by rw [he]; exact ce.1
  have g0 : 0 ≤ g.val := by rw [hg]; exact cg.1
  rcases hbud : r.budget with cap | f
  · simp only
    step with unsigned_spec g g0 as ⟨gu, hgu⟩
    by_cases hover : gu > cap
    · simp only [hover, ↓reduceIte, WP.spec_ok]
      refine ⟨hext, hadm, hdual, hguard, cap, hbud, ?_⟩
      rw [← hg, ← hgu]
      exact_mod_cast (by simpa using hover : cap.val < gu.val)
    · simp only [hover, ↓reduceIte]
      step with unsigned_spec e e0 as ⟨eu, heu⟩
      refine ⟨⟨hext, hadm, hdual, hguard, ?_⟩, by rw [heu, he], by rw [hgu, hg]⟩
      simp only [BudgetOK, hbud]
      rw [← hg, ← hgu]
      exact_mod_cast (by simpa using hover : gu.val ≤ cap.val)
  · simp only
    have eB : e.val ≤ energyCap := by rw [he]; exact eCap
    have gB : g.val ≤ 64 * gapCap := by
      rw [hg]; have := cg.2
      have : (mesh.input.len.val : ℤ) ≤ 64 := by exact_mod_cast hlen
      nlinarith [show (0 : ℤ) ≤ gapCap by unfold gapCap; positivity]
    step with lower_spec e g e0 g0 as ⟨lo, hlo'⟩
    have hlo : lo.val = lowerOf mesh.input r := by rw [hlo', lowerOf, he, hg]
    have lo0 : 0 ≤ lo.val := by rw [hlo, lowerOf]; exact le_max_left _ _
    have loE : lo.val ≤ e.val := by
      rw [hlo, lowerOf, ← he, ← hg]; exact max_le e0 (by omega)
    have hfb : f.val < 2 ^ 16 := by simpa using f.hBounds
    step as ⟨f1, hf1⟩
    step as ⟨sc, hsc⟩
    have hf : f1.val = f.val := by rw [hf1, widen_u16]
    have hs : sc.val = 256 := by rw [hsc, factor_scale_val]
    step as ⟨sq, hsq⟩
    have hprod1 : |e.val * sq.val| ≤ energyCap * 65536 :=
      productBound (by rw [abs_le]; constructor <;> omega) (by rw [hsq, hs]; norm_num)
    rw [abs_le] at hprod1
    simp only [energyCap, wordSpan] at hprod1 eB
    step as ⟨lhs, hlhs⟩
    have hf0 : 0 ≤ f1.val ∧ f1.val ≤ 2 ^ 16 - 1 := by rw [hf]; constructor <;> omega
    have hffp : |f1.val * f1.val| ≤ (2 ^ 16 - 1) * (2 ^ 16 - 1) :=
      productBound (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega)
    rw [abs_le] at hffp
    step as ⟨fsq, hfsq⟩
    have hfsqb : 0 ≤ fsq.val ∧ fsq.val ≤ (2 ^ 16 - 1) ^ 2 := by
      rw [hfsq, hf]; constructor
      · positivity
      · have : (f.val : ℤ) ≤ 2 ^ 16 - 1 := by omega
        nlinarith
    have hprod2 : |fsq.val * lo.val| ≤ (2 ^ 16 - 1) ^ 2 * energyCap :=
      productBound (by rw [abs_le]; constructor <;> omega)
        (by rw [abs_le]; unfold energyCap wordSpan; constructor <;> omega)
    have cap := depth_cap_sharp.1
    rw [show rt0_mesh.RT0_MESH_MAX_DEPTH.val = 11 by simp [rt0_mesh.RT0_MESH_MAX_DEPTH]] at cap
    simp only [extremeRelative, wordSpan] at cap
    simp only [energyCap, wordSpan] at hprod2
    rw [abs_le] at hprod2
    step as ⟨rhs, hrhs⟩
    by_cases hgt : lhs > rhs
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      refine ⟨hext, hadm, hdual, hguard, f, hbud, ?_⟩
      have := (by simpa using hgt : rhs.val < lhs.val)
      rw [hrhs, hfsq, hlhs, hsq, hs, hf, hlo, he] at this
      push_cast at this ⊢
      linarith
    · simp only [hgt, ↓reduceIte]
      step with unsigned_spec e e0 as ⟨eu, heu⟩
      step with unsigned_spec g g0 as ⟨gu, hgu⟩
      refine ⟨⟨hext, hadm, hdual, hguard, ?_⟩, by rw [heu, he], by rw [hgu, hg]⟩
      simp only [BudgetOK, hbud]
      have := (by simpa using hgt : lhs.val ≤ rhs.val)
      rw [hrhs, hfsq, hlhs, hsq, hs, hf, hlo, he] at this
      push_cast at this ⊢
      linarith

theorem gapRefusal_unique {input : Input} {r : Request} {e e' : rt0_mesh.Rt0GapRefusal}
    (h : GapRefusal input r e) (h' : GapRefusal input r e') : e = e' := by
  rcases e with m | m | m | m | _ | _ <;> rcases e' with m' | m' | m' | m' | _ | _ <;>
    simp only [GapRefusal] at h h'
  all_goals first
    | rfl
    | (rw [firstFail_unique h h'])
    | (rw [firstFail_unique h.2 h'.2])
    | (rw [firstFail_unique h.2.2 h'.2.2])
    | (rw [firstFail_unique h.2.2.2 h'.2.2.2])
    | (exfalso; exact h.2.1 (h'.1 _ h.1))
    | (exfalso; exact h'.2.1 (h.1 _ h'.1))
    | (exfalso; exact h.2.2.1 (h'.2.1 _ h.2.1))
    | (exfalso; exact h'.2.2.1 (h.2.1 _ h'.2.1))
    | (exfalso; exact h.2.2.2.1 (h'.2.2.1 _ h.2.2.1))
    | (exfalso; exact h'.2.2.2.1 (h.2.2.1 _ h'.2.2.1))
    | (exfalso; exact h.2.2.2.2.1 (h'.2.2.2.1 _ h.2.2.2.1))
    | (exfalso; exact h'.2.2.2.2.1 (h.2.2.2.1 _ h'.2.2.2.1))
    | (exfalso; obtain ⟨c, hc1, -⟩ := h.2.2.2.2; obtain ⟨f, hf1, -⟩ := h'.2.2.2.2
       rw [hc1] at hf1; cases hf1)

theorem not_accepts_of_refusal {input : Input} {r : Request} {e : rt0_mesh.Rt0GapRefusal}
    (h : GapRefusal input r e) : ¬ GapAccepts input r := by
  intro ⟨h1, h2, h3, h4, h5⟩
  rcases e with m | m | m | m | _ | _ <;> simp only [GapRefusal] at h
  · exact h.2.1 (h1 _ h.1)
  · exact h.2.2.1 (h2 _ h.2.1)
  · exact h.2.2.2.1 (h3 _ h.2.2.1)
  · exact h.2.2.2.2.1 (h4 _ h.2.2.2.1)
  · obtain ⟨c, hc, hlt⟩ := h.2.2.2.2
    simp only [BudgetOK, hc] at h5
    omega
  · obtain ⟨f, hf, hlt⟩ := h.2.2.2.2
    simp only [BudgetOK, hf] at h5
    omega

theorem certified_of_certify {input : Input} {mesh : rt0_mesh.Rt0Quadtree}
    (hm : rt0_mesh.certify_rt0_quadtree input = ok (.Ok mesh)) :
    mesh.input = input ∧ Certified mesh.input := by
  obtain ⟨h1, h2⟩ := (certify_accepts_iff input mesh).1 hm
  exact ⟨h1, h1 ▸ h2⟩

/-- On every certified mesh the verifier returns a result for every request. -/
theorem verify_total {input : Input} {mesh : rt0_mesh.Rt0Quadtree}
    (hm : rt0_mesh.certify_rt0_quadtree input = ok (.Ok mesh)) (r : Request) :
    ∃ res, rt0_mesh.verify_rt0_gap mesh r = ok res := by
  obtain ⟨res, hres, -⟩ :=
    spec_imp_exists (verify_spec mesh r (certified_of_certify hm).2)
  exact ⟨res, hres⟩

theorem verify_refusal_iff {input : Input} {mesh : rt0_mesh.Rt0Quadtree}
    (hm : rt0_mesh.certify_rt0_quadtree input = ok (.Ok mesh)) (r : Request)
    (e : rt0_mesh.Rt0GapRefusal) :
    rt0_mesh.verify_rt0_gap mesh r = ok (.Err e) ↔ GapRefusal mesh.input r e := by
  obtain ⟨res, hres, post⟩ :=
    spec_imp_exists (verify_spec mesh r (certified_of_certify hm).2)
  rw [hres]
  constructor
  · intro h
    simp only [ok.injEq] at h
    rw [h] at post
    exact post
  · intro h
    rcases res with cert | e'
    · exact absurd post.2.2.1 (not_accepts_of_refusal h)
    · rw [gapRefusal_unique post h]

theorem verify_accepts_iff {input : Input} {mesh : rt0_mesh.Rt0Quadtree}
    (hm : rt0_mesh.certify_rt0_quadtree input = ok (.Ok mesh)) (r : Request) :
    (∃ cert, rt0_mesh.verify_rt0_gap mesh r = ok (.Ok cert)) ↔ GapAccepts mesh.input r := by
  obtain ⟨res, hres, post⟩ :=
    spec_imp_exists (verify_spec mesh r (certified_of_certify hm).2)
  rw [hres]
  constructor
  · rintro ⟨cert, h⟩
    simp only [ok.injEq] at h
    rw [h] at post
    exact post.2.2.1
  · intro h
    rcases res with cert | e
    · exact ⟨cert, rfl⟩
    · exact absurd h (not_accepts_of_refusal post)

/-- An accepted certificate carries the exact energy and gap sums. -/
theorem verify_numerators {input : Input} {mesh : rt0_mesh.Rt0Quadtree}
    (hm : rt0_mesh.certify_rt0_quadtree input = ok (.Ok mesh)) {r : Request}
    {cert : rt0_mesh.CertifiedRt0Gap} (h : rt0_mesh.verify_rt0_gap mesh r = ok (.Ok cert)) :
    cert.mesh = mesh ∧ cert.request = r ∧
      (cert.energy_numerator.val : ℤ) = energySum mesh.input r mesh.input.len.val ∧
      (cert.gap_numerator.val : ℤ) = gapSum mesh.input r mesh.input.len.val := by
  obtain ⟨res, hres, post⟩ :=
    spec_imp_exists (verify_spec mesh r (certified_of_certify hm).2)
  rw [hres] at h
  simp only [ok.injEq] at h
  rw [h] at post
  exact ⟨post.1, post.2.1, post.2.2.2.1, post.2.2.2.2⟩

/-! ## The certified-mesh hypothesis is needed -/

/-- A root-level leaf with every side `Exterior`. -/
def rootLeaf : Leaf := ⟨⟨0#u8, 0#u16, 0#u16⟩, ⟨.Exterior, .Exterior, .Exterior, .Exterior⟩⟩

/-- Sixty-four copies of the root at depth 11: every check of certification but the area sum
passes. -/
def rootsInput : Input := ⟨11#u8, 64#u16, ⟨List.replicate 64 rootLeaf, by simp⟩⟩

def maxFaces : leaf.Rt0Faces := ⟨2147483647#i32, 2147483647#i32, 2147483647#i32, 2147483647#i32⟩
def minFaces : leaf.Rt0Faces := ⟨(-2147483648)#i32, (-2147483648)#i32, (-2147483648)#i32,
  (-2147483648)#i32⟩

/-- Traces `sgn(s) 2^12 (3 (2^32 − 1))`: every residual of an extreme root leaf vanishes. -/
def rootDual : rt0_mesh.Rt0LeafDual :=
  ⟨0#i64, ⟨(-52776558120960)#i64, 52776558120960#i64, (-52776558120960)#i64,
    52776558120960#i64⟩⟩

/-- Opposite extreme words on every leaf, the zero-residual dual, the largest factor. -/
def rootsRequest : Request :=
  ⟨⟨List.replicate 64 ⟨0#i32, maxFaces, minFaces⟩, by simp⟩,
   ⟨List.replicate 64 maxFaces, by simp⟩,
   ⟨List.replicate 64 rootDual, by simp⟩,
   .Relative 65535#u16⟩

theorem replicate_get {α : Type} [Inhabited α] (x : α) (k : ℕ) (hk : k < 64) :
    (List.replicate 64 x)[k]! = x := by
  rw [getElem!_pos (List.replicate 64 x) k (by rw [List.length_replicate]; exact hk)]
  exact List.getElem_replicate _

theorem roots_leaf (k : ℕ) (hk : k < 64) : leafAt rootsInput k = rootLeaf :=
  replicate_get rootLeaf k hk

theorem roots_candidate (k : ℕ) (hk : k < 64) : candidateAt rootsRequest k = maxFaces :=
  replicate_get maxFaces k hk

theorem roots_problem (k : ℕ) (hk : k < 64) :
    problemAt rootsRequest k = ⟨0#i32, maxFaces, minFaces⟩ :=
  replicate_get _ k hk

theorem roots_dual (k : ℕ) (hk : k < 64) : dualAt rootsRequest k = rootDual :=
  replicate_get rootDual k hk

theorem roots_claim (k : ℕ) (hk : k < 64) (s : Side) :
    claimOf (leafAt rootsInput k).sides s = .Exterior := by
  rw [roots_leaf k hk]; rcases s with _ | _ | _ | _ <;> rfl

theorem roots_residual (k : ℕ) (hk : k < 64) (s : Side) :
    residualOf rootsInput rootsRequest k s = 0 := by
  simp only [residualOf, carriedOf, errOf, heightOf, roots_leaf k hk,
    roots_candidate k hk, roots_problem k hk, roots_dual k hk]
  rcases s with _ | _ | _ | _ <;>
    simp [rootLeaf, rootsInput, rootDual, maxFaces, minFaces, faceOf, traceOf, opp, sgn, claimOf]

theorem roots_energy (k : ℕ) (hk : k < 64) :
    energyOf rootsInput rootsRequest k = energyCap := by
  rw [extreme_energy]
  · rw [heightOf, roots_leaf k hk]
    simp [energyCap, rootLeaf, rootsInput]
  · intro s; rw [roots_candidate k hk]; rcases s with _ | _ | _ | _ <;> rfl
  · intro s; rw [roots_problem k hk]; rcases s with _ | _ | _ | _ <;> rfl

theorem roots_not_certified :
    rt0_mesh.certify_rt0_quadtree rootsInput = ok (.Err .AreaMismatch) := by
  rw [certify_refusal_iff]
  refine ⟨by simp [rootsInput], by simp [rootsInput], fun k hk => ?_, fun k hk s => ?_, ?_⟩
  · have hk' : k < 64 := by simpa [rootsInput] using hk
    rw [roots_leaf k hk']
    simp [InRange, cellOf, rootLeaf]
  · have hk' : k < 64 := by simpa [rootsInput] using hk
    unfold SideValid
    rw [roots_claim k hk', roots_leaf k hk']
    rcases s with _ | _ | _ | _ <;>
      simp [ClaimHolds, rootLeaf, cellOf, toSide, Navier.HangingFaceFlux.Quadtree.Cell.across]
  · unfold areaOf
    have hl : rootsInput.len.val = 64 := by simp [rootsInput]
    have hd : rootsInput.depth.val = 11 := by simp [rootsInput]
    rw [hl, hd, Finset.sum_congr rfl fun k hk => by rw [roots_leaf k (Finset.mem_range.mp hk)]]
    simp [rootLeaf]

/-- Control for the certified-mesh hypothesis of `verify_total`: on the 64 root leaves, which
certification refuses, every check before the budget passes, the energy is 64 times the cap,
and the relative product overflows, so the verifier returns no result. -/
theorem roots_overflow (res : core.result.Result rt0_mesh.CertifiedRt0Gap rt0_mesh.Rt0GapRefusal) :
    rt0_mesh.verify_rt0_gap ⟨rootsInput⟩ rootsRequest ≠ ok res := by
  intro h
  have hl64 : rootsInput.len.val = 64 := by simp [rootsInput]
  have hlen : rootsInput.len.val ≤ 64 := by omega
  have hd : rootsInput.depth.val ≤ 11 := by simp [rootsInput]
  have hidx : ∀ k < rootsInput.len.val, ∀ s, IndexOK (claimOf (leafAt rootsInput k).sides s) :=
    fun k hk s => by rw [roots_claim k (by omega)]; trivial
  have hlev : ∀ k < rootsInput.len.val,
      (leafAt rootsInput k).cell.level.val ≤ rootsInput.depth.val :=
    fun k hk => by rw [roots_leaf k (by omega)]; simp [rootLeaf]
  have guard : ∀ k < rootsInput.len.val, InGuard rootsInput rootsRequest k := by
    intro k hk s
    rw [roots_residual k (by omega)]
    have : 0 ≤ guardOf rootsInput k := by unfold guardOf; positivity
    constructor <;> linarith
  obtain ⟨o1, h1, p1⟩ := spec_imp_exists (first_noncanonical_exterior_spec rootsInput rootsRequest hlen)
  obtain ⟨o2, h2, p2⟩ := spec_imp_exists (first_inadmissible_spec rootsInput rootsRequest hlen hidx)
  obtain ⟨o3, h3, p3⟩ := spec_imp_exists
    (first_noncanonical_dual_spec rootsInput rootsRequest hlen hidx)
  obtain ⟨o4, h4, p4⟩ := spec_imp_exists (sums_spec rootsInput rootsRequest hlen hd hlev hidx)
  have e1 : o1 = none := by
    rcases o1 with _ | m
    · rfl
    · exfalso; obtain ⟨hm, hn, -⟩ := p1; apply hn; intro s
      simp only [SideExteriorCanonical, roots_claim m.val (by omega)]
  have e2 : o2 = none := by
    rcases o2 with _ | m
    · rfl
    · exfalso; obtain ⟨hm, hn, -⟩ := p2; apply hn
      refine ⟨?_, fun s => ?_⟩
      · rw [roots_candidate m.val (by omega), roots_problem m.val (by omega)]
        simp [netOf, maxFaces]
      · simp only [SideAdmitted, roots_claim m.val (by omega), roots_candidate m.val (by omega),
          roots_problem m.val (by omega)]
  have e3 : o3 = none := by
    rcases o3 with _ | m
    · rfl
    · exfalso; obtain ⟨hm, hn, -⟩ := p3; apply hn; intro s
      simp only [SideDualCanonical, roots_claim m.val (by omega)]
  rcases o4 with ⟨e, g⟩ | m
  swap
  · exact p4.2.1 (guard m.val p4.1)
  obtain ⟨-, he, hg⟩ := p4
  have hE : e.val = 64 * energyCap := by
    rw [he, energySum, hl64, Finset.sum_congr rfl fun k hk =>
      roots_energy k (Finset.mem_range.mp hk)]
    simp
  have hG : g.val = 0 := by
    rw [hg, gapSum]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k < 64 := by simpa [hl64] using hk
    simp [gapOf, roots_residual k hk', axisZ]
  unfold rt0_mesh.verify_rt0_gap at h
  rw [h1, e1] at h
  simp only [bind_tc_ok] at h
  rw [h2, e2] at h
  simp only [bind_tc_ok] at h
  rw [h3, e3] at h
  simp only [bind_tc_ok] at h
  rw [h4] at h
  simp only [bind_tc_ok, show rootsRequest.budget = .Relative 65535#u16 from rfl] at h
  have egt : e > g := by simp [IScalar.lt_equiv, hE, hG, energyCap, wordSpan]
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  simp only [egt, ↓reduceIte] at h
  obtain ⟨d, hd1, hd2⟩ := spec_imp_exists (IScalar.sub_spec (x := e) (y := g)
    (by rw [hE, hG]; norm_num [I128.min, I128.numBits, energyCap, wordSpan])
    (by rw [hE, hG]; norm_num [I128.max, I128.numBits, energyCap, wordSpan]))
  rw [hd1] at h
  simp only [bind_tc_ok, lift] at h
  have hf1 : (UScalar.hcast .I128 (65535#u16)).val = 65535 := by rw [widen_u16]; rfl
  generalize UScalar.hcast .I128 (65535#u16) = F at h hf1
  have hs := factor_scale_val
  obtain ⟨sq, sq1, sq2⟩ := spec_imp_exists (IScalar.mul_spec
    (x := UScalar.hcast .I128 leaf.RT0_FACTOR_SCALE) (y := UScalar.hcast .I128 leaf.RT0_FACTOR_SCALE)
    (by rw [hs]; norm_num [I128.min, I128.numBits])
    (by rw [hs]; norm_num [I128.max, I128.numBits]))
  rw [sq1] at h
  simp only [bind_tc_ok] at h
  obtain ⟨lhs, l1, l2⟩ := spec_imp_exists (IScalar.mul_spec (x := e) (y := sq)
    (by rw [hE, sq2, hs]; norm_num [I128.min, I128.numBits, energyCap, wordSpan])
    (by rw [hE, sq2, hs]; norm_num [I128.max, I128.numBits, energyCap, wordSpan]))
  rw [l1] at h
  simp only [bind_tc_ok] at h
  obtain ⟨fsq, f1, f2⟩ := spec_imp_exists (IScalar.mul_spec
    (x := F) (y := F)
    (by rw [hf1]; norm_num [I128.min, I128.numBits])
    (by rw [hf1]; norm_num [I128.max, I128.numBits]))
  rw [f1] at h
  simp only [bind_tc_ok] at h
  have over : ¬ (IScalar.min .I128 ≤ fsq.val * d.val ∧ fsq.val * d.val ≤ IScalar.max .I128) := by
    rw [f2, hf1, hd2, hE, hG]
    norm_num [IScalar.min, IScalar.max, I128.min, I128.max, I128.numBits, energyCap, wordSpan]
  have hm := IScalar.mul_equiv fsq d
  have e : fsq * d = IScalar.mul fsq d := rfl
  rw [← e] at hm
  rcases hz : fsq * d with z | err | _
  · rw [hz] at hm
    exact over ⟨hm.1, hm.2.1⟩
  · rw [hz] at h
    simp at h
  · rw [hz] at h
    simp at h

/-! ## Padding independence -/

/-- Two inputs of the same depth and length whose leaves agree below the length. -/
structure SameLeaves (i1 i2 : Input) : Prop where
  depth : i1.depth = i2.depth
  len : i1.len = i2.len
  leaves : ∀ k < i1.len.val, leafAt i1 k = leafAt i2 k

/-- Two requests of the same budget whose entries agree below `n`. -/
structure SameRequest (n : ℕ) (r1 r2 : Request) : Prop where
  budget : r1.budget = r2.budget
  problem : ∀ k < n, problemAt r1 k = problemAt r2 k
  candidate : ∀ k < n, candidateAt r1 k = candidateAt r2 k
  dual : ∀ k < n, dualAt r1 k = dualAt r2 k

theorem firstFail_congr {n : ℕ} {P Q : ℕ → Prop} (h : ∀ k < n, P k ↔ Q k) (o : Option U16) :
    FirstFail n P o ↔ FirstFail n Q o := by
  rcases o with _ | m
  · exact ⟨fun hp k hk => (h k hk).1 (hp k hk), fun hq k hk => (h k hk).2 (hq k hk)⟩
  · constructor
    · rintro ⟨hm, hn, hb⟩
      exact ⟨hm, fun hq => hn ((h _ hm).2 hq), fun k hk => (h k (by omega)).1 (hb k hk)⟩
    · rintro ⟨hm, hn, hb⟩
      exact ⟨hm, fun hp => hn ((h _ hm).1 hp), fun k hk => (h k (by omega)).2 (hb k hk)⟩

theorem SameLeaves.leafHas {i1 i2 : Input} (h : SameLeaves i1 i2) (m : ℕ) (c : QCell) :
    LeafHas i1 m c ↔ LeafHas i2 m c := by
  unfold LeafHas
  rw [← h.len]
  constructor
  · rintro ⟨hm, hc⟩
    exact ⟨hm, by rw [← h.leaves m hm]; exact hc⟩
  · rintro ⟨hm, hc⟩
    exact ⟨hm, by rw [h.leaves m hm]; exact hc⟩

theorem SameLeaves.claimHolds {i1 i2 : Input} (h : SameLeaves i1 i2) (K : QCell) (s : QSide)
    (c : Claim) : ClaimHolds i1 K s c ↔ ClaimHolds i2 K s c := by
  rcases c with _ | m | m | ⟨f, g⟩ <;> simp only [ClaimHolds, h.leafHas]

theorem SameLeaves.sideValid {i1 i2 : Input} (h : SameLeaves i1 i2) {k : ℕ} (hk : k < i1.len.val)
    (s : Side) : SideValid i1 k s ↔ SideValid i2 k s := by
  unfold SideValid
  rw [h.leaves k hk]
  exact h.claimHolds _ _ _

theorem SameLeaves.rangeOK {i1 i2 : Input} (h : SameLeaves i1 i2) : RangeOK i1 ↔ RangeOK i2 := by
  unfold RangeOK
  rw [← h.len, ← h.depth]
  exact forall₂_congr fun k hk => by rw [h.leaves k hk]

theorem SameLeaves.claimsOK {i1 i2 : Input} (h : SameLeaves i1 i2) : ClaimsOK i1 ↔ ClaimsOK i2 := by
  unfold ClaimsOK
  rw [← h.len]
  exact forall₂_congr fun k hk => forall_congr' fun s => h.sideValid hk s

theorem SameLeaves.firstBadClaim {i1 i2 : Input} (h : SameLeaves i1 i2)
    (o : Option (U16 × Side)) : FirstBadClaim i1 o ↔ FirstBadClaim i2 o := by
  rcases o with _ | ⟨m, s⟩
  · exact h.claimsOK
  · simp only [FirstBadClaim]
    rw [← h.len]
    constructor
    · rintro ⟨hm, hn, ht, hk⟩
      exact ⟨hm, fun hv => hn ((h.sideValid hm s).2 hv), fun t ht' => (h.sideValid hm t).1 (ht t ht'),
        fun k hk' t => (h.sideValid (by omega) t).1 (hk k hk' t)⟩
    · rintro ⟨hm, hn, ht, hk⟩
      exact ⟨hm, fun hv => hn ((h.sideValid hm s).1 hv), fun t ht' => (h.sideValid hm t).2 (ht t ht'),
        fun k hk' t => (h.sideValid (by omega) t).2 (hk k hk' t)⟩

theorem SameLeaves.area_eq {i1 i2 : Input} (h : SameLeaves i1 i2) : areaOf i1 = areaOf i2 := by
  unfold areaOf
  rw [← h.len, ← h.depth]
  exact Finset.sum_congr rfl fun k hk => by rw [h.leaves k (Finset.mem_range.mp hk)]

theorem SameLeaves.meshRefusal {i1 i2 : Input} (h : SameLeaves i1 i2)
    (e : rt0_mesh.Rt0MeshRefusal) : MeshRefusal i1 e ↔ MeshRefusal i2 e := by
  have hl : i1.len.val = i2.len.val := by rw [h.len]
  have hd : i1.depth.val = i2.depth.val := by rw [h.depth]
  rcases e with _ | _ | m | ⟨m, s⟩ | _
  · simp only [MeshRefusal, hl]
  · simp only [MeshRefusal, hl, hd]
  · simp only [MeshRefusal, ← hl, ← hd]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      firstFail_congr (fun k hk => by rw [h.leaves k hk]) _
  · simp only [MeshRefusal, ← hl, ← hd]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr h.rangeOK (h.firstBadClaim _)
  · simp only [MeshRefusal, ← hl, ← hd]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr h.rangeOK (and_congr h.claimsOK (by rw [h.area_eq]))

theorem SameLeaves.certified {i1 i2 : Input} (h : SameLeaves i1 i2) :
    Certified i1 ↔ Certified i2 := by
  have hl : i1.len.val = i2.len.val := by rw [h.len]
  have hd : i1.depth.val = i2.depth.val := by rw [h.depth]
  constructor
  · intro c
    exact ⟨by have := c.capacity; omega, by have := c.depth; omega, h.rangeOK.1 c.range,
      h.claimsOK.1 c.claims, by rw [← h.area_eq, ← hd]; exact c.area⟩
  · intro c
    exact ⟨by have := c.capacity; omega, by have := c.depth; omega, h.rangeOK.2 c.range,
      h.claimsOK.2 c.claims, by rw [h.area_eq, hd]; exact c.area⟩

/-- Padding independence of certification refusals: two inputs with the same depth and length
whose leaves agree below the length are refused with the same reason, or neither is. -/
theorem certify_refusal_padding {i1 i2 : Input} (h : SameLeaves i1 i2)
    (e : rt0_mesh.Rt0MeshRefusal) :
    rt0_mesh.certify_rt0_quadtree i1 = ok (.Err e) ↔
      rt0_mesh.certify_rt0_quadtree i2 = ok (.Err e) := by
  rw [certify_refusal_iff, certify_refusal_iff]
  exact h.meshRefusal e

/-- Padding independence of certification acceptance: of two inputs with the same depth and length
whose leaves agree below the length, certification accepts both or neither. -/
theorem certify_accepts_padding {i1 i2 : Input} (h : SameLeaves i1 i2) :
    rt0_mesh.certify_rt0_quadtree i1 = ok (.Ok ⟨i1⟩) ↔
      rt0_mesh.certify_rt0_quadtree i2 = ok (.Ok ⟨i2⟩) := by
  rw [certify_accepts_iff, certify_accepts_iff]
  exact ⟨fun ⟨_, c⟩ => ⟨rfl, h.certified.1 c⟩, fun ⟨_, c⟩ => ⟨rfl, h.certified.2 c⟩⟩

/-- A claim whose indices lie below `n`. -/
def ClaimBelow (n : ℕ) : Claim → Prop
  | .Exterior => True
  | .Equal m => m.val < n
  | .Coarser m => m.val < n
  | .Finer f g => f.val < n ∧ g.val < n

theorem claimBelow_of_valid {input : Input} {k : ℕ} {s : Side} (h : SideValid input k s) :
    ClaimBelow input.len.val (claimOf (leafAt input k).sides s) := by
  unfold SideValid at h
  generalize claimOf (leafAt input k).sides s = c at h ⊢
  rcases c with _ | m | m | ⟨f, g⟩ <;> simp only [ClaimHolds, ClaimBelow, LeafHas] at h ⊢
  · obtain ⟨B, -, hm, -⟩ := h; exact hm
  · obtain ⟨B, -, -, hm, -⟩ := h; exact hm
  · obtain ⟨B, -, ⟨hf, -⟩, ⟨hg, -⟩⟩ := h; exact ⟨hf, hg⟩

/-- The checks and residual of one side of leaf `k` agree on two inputs and requests that agree on
the depth, on leaf `k`, and on the request entries below `n`, when `k` and the indices it claims
on that side lie below `n`. -/
theorem side_congr {i1 i2 : Input} {r1 r2 : Request} {k n : ℕ} (hd : i1.depth = i2.depth)
    (hk : leafAt i1 k = leafAt i2 k) (hr : SameRequest n r1 r2) (hkn : k < n) (s : Side)
    (hc : ClaimBelow n (claimOf (leafAt i1 k).sides s)) :
    (SideExteriorCanonical i1 r1 k s ↔ SideExteriorCanonical i2 r2 k s) ∧
      (SideAdmitted i1 r1 k s ↔ SideAdmitted i2 r2 k s) ∧
      (SideDualCanonical i1 r1 k s ↔ SideDualCanonical i2 r2 k s) ∧
      residualOf i1 r1 k s = residualOf i2 r2 k s := by
  simp only [SideExteriorCanonical, SideAdmitted, SideDualCanonical, residualOf, carriedOf, errOf,
    heightOf, ← hk, ← hd, hr.candidate k hkn, hr.problem k hkn, hr.dual k hkn]
  generalize claimOf (leafAt i1 k).sides s = c at hc ⊢
  rcases c with _ | m | m | ⟨f, g⟩
  · simp
  · simp only [ClaimBelow] at hc
    simp only [hr.candidate _ hc, hr.dual _ hc, and_self]
  · simp only [ClaimBelow] at hc
    simp only [hr.candidate _ hc, and_self]
  · simp only [ClaimBelow] at hc
    simp only [hr.candidate _ hc.1, hr.candidate _ hc.2, hr.dual _ hc.1, hr.dual _ hc.2, and_self]

/-- Every check and term of leaf `k` agrees on two inputs and requests that agree on the depth, on
leaf `k`, and on the request entries below `n`, when `k` and every index it claims lie below
`n`. -/
theorem leaf_congr {i1 i2 : Input} {r1 r2 : Request} {k n : ℕ} (hd : i1.depth = i2.depth)
    (hk : leafAt i1 k = leafAt i2 k) (hr : SameRequest n r1 r2) (hkn : k < n)
    (hc : ∀ s, ClaimBelow n (claimOf (leafAt i1 k).sides s)) :
    (ExteriorCanonical i1 r1 k ↔ ExteriorCanonical i2 r2 k) ∧
      (Admitted i1 r1 k ↔ Admitted i2 r2 k) ∧
      (DualCanonical i1 r1 k ↔ DualCanonical i2 r2 k) ∧
      (InGuard i1 r1 k ↔ InGuard i2 r2 k) ∧
      energyOf i1 r1 k = energyOf i2 r2 k ∧ gapOf i1 r1 k = gapOf i2 r2 k := by
  have side := fun s => side_congr hd hk hr hkn s (hc s)
  have hg : guardOf i1 k = guardOf i2 k := by simp only [guardOf, heightOf, hk, hd]
  refine ⟨forall_congr' fun s => (side s).1, ?_, forall_congr' fun s => (side s).2.2.1,
    forall_congr' fun s => by rw [(side s).2.2.2, hg], ?_, ?_⟩
  · unfold Admitted
    rw [hr.candidate k hkn, hr.problem k hkn]
    exact and_congr_right fun _ => forall_congr' fun s => (side s).2.1
  · simp only [energyOf, errOf, heightOf, hk, hd, hr.candidate k hkn, hr.problem k hkn]
  · simp only [gapOf, (side _).2.2.2]

/-- On inputs that agree below the length and whose claims all hold, with requests that agree on
the budget and the entries below the length, the refusal conditions, the acceptance condition and
the energy and gap sums of verification agree. -/
theorem gap_congr {i1 i2 : Input} {r1 r2 : Request} (h : SameLeaves i1 i2)
    (hr : SameRequest i1.len.val r1 r2) (hc : ClaimsOK i1) :
    (∀ e, GapRefusal i1 r1 e ↔ GapRefusal i2 r2 e) ∧ (GapAccepts i1 r1 ↔ GapAccepts i2 r2) ∧
      energySum i1 r1 i1.len.val = energySum i2 r2 i2.len.val ∧
      gapSum i1 r1 i1.len.val = gapSum i2 r2 i2.len.val := by
  have hl : i1.len.val = i2.len.val := by rw [h.len]
  have leaf := fun k (hk : k < i1.len.val) =>
    leaf_congr h.depth (h.leaves k hk) hr hk fun s => claimBelow_of_valid (hc k hk s)
  have ext : ExtOK i1 r1 ↔ ExtOK i2 r2 := by
    unfold ExtOK; rw [← hl]; exact forall₂_congr fun k hk => (leaf k hk).1
  have adm : AdmOK i1 r1 ↔ AdmOK i2 r2 := by
    unfold AdmOK; rw [← hl]; exact forall₂_congr fun k hk => (leaf k hk).2.1
  have dual : DualOK i1 r1 ↔ DualOK i2 r2 := by
    unfold DualOK; rw [← hl]; exact forall₂_congr fun k hk => (leaf k hk).2.2.1
  have guard : GuardOK i1 r1 ↔ GuardOK i2 r2 := by
    unfold GuardOK; rw [← hl]; exact forall₂_congr fun k hk => (leaf k hk).2.2.2.1
  have es : energySum i1 r1 i1.len.val = energySum i2 r2 i2.len.val := by
    unfold energySum; rw [← hl]
    exact Finset.sum_congr rfl fun k hk => (leaf k (Finset.mem_range.mp hk)).2.2.2.2.1
  have gs : gapSum i1 r1 i1.len.val = gapSum i2 r2 i2.len.val := by
    unfold gapSum; rw [← hl]
    exact Finset.sum_congr rfl fun k hk => (leaf k (Finset.mem_range.mp hk)).2.2.2.2.2
  have lo : lowerOf i1 r1 = lowerOf i2 r2 := by unfold lowerOf; rw [es, gs]
  have bud : BudgetOK i1 r1 ↔ BudgetOK i2 r2 := by
    unfold BudgetOK; rw [hr.budget, es, gs, lo]
  refine ⟨fun e => ?_, and_congr ext (and_congr adm (and_congr dual (and_congr guard bud))), es, gs⟩
  rcases e with m | m | m | m | _ | _ <;> simp only [GapRefusal]
  · rw [← hl]; exact firstFail_congr (fun k hk => (leaf k hk).1) _
  · rw [← hl]; exact and_congr ext (firstFail_congr (fun k hk => (leaf k hk).2.1) _)
  · rw [← hl]
    exact and_congr ext (and_congr adm (firstFail_congr (fun k hk => (leaf k hk).2.2.1) _))
  · rw [← hl]
    exact and_congr ext (and_congr adm (and_congr dual
      (firstFail_congr (fun k hk => (leaf k hk).2.2.2.1) _)))
  · rw [hr.budget, gs]
    exact and_congr ext (and_congr adm (and_congr dual (and_congr guard Iff.rfl)))
  · rw [hr.budget, es, lo]
    exact and_congr ext (and_congr adm (and_congr dual (and_congr guard Iff.rfl)))

/-- Padding independence of verification: on two certified inputs that agree below the length,
with requests that agree on the budget and on the entries below the length, the verifier names
the same refusal. -/
theorem verify_refusal_padding {i1 i2 : Input} {r1 r2 : Request} (h : SameLeaves i1 i2)
    (hr : SameRequest i1.len.val r1 r2) (hm : rt0_mesh.certify_rt0_quadtree i1 = ok (.Ok ⟨i1⟩))
    (e : rt0_mesh.Rt0GapRefusal) :
    rt0_mesh.verify_rt0_gap ⟨i1⟩ r1 = ok (.Err e) ↔ rt0_mesh.verify_rt0_gap ⟨i2⟩ r2 = ok (.Err e) := by
  have hm2 := (certify_accepts_padding h).1 hm
  rw [verify_refusal_iff hm, verify_refusal_iff hm2]
  exact (gap_congr h hr (certified_of_certify hm).2.claims).1 e

/-- Padding independence of acceptance: under the hypotheses of `verify_refusal_padding` the
verifier accepts on both meshes or on neither, and two accepted certificates carry the same
energy and gap numerators. -/
theorem verify_accepts_padding {i1 i2 : Input} {r1 r2 : Request} (h : SameLeaves i1 i2)
    (hr : SameRequest i1.len.val r1 r2) (hm : rt0_mesh.certify_rt0_quadtree i1 = ok (.Ok ⟨i1⟩)) :
    ((∃ cert, rt0_mesh.verify_rt0_gap ⟨i1⟩ r1 = ok (.Ok cert)) ↔
      ∃ cert, rt0_mesh.verify_rt0_gap ⟨i2⟩ r2 = ok (.Ok cert)) ∧
    ∀ c1 c2, rt0_mesh.verify_rt0_gap ⟨i1⟩ r1 = ok (.Ok c1) →
      rt0_mesh.verify_rt0_gap ⟨i2⟩ r2 = ok (.Ok c2) →
      c1.energy_numerator = c2.energy_numerator ∧ c1.gap_numerator = c2.gap_numerator := by
  have hm2 := (certify_accepts_padding h).1 hm
  obtain ⟨-, acc, es, gs⟩ := gap_congr h hr (certified_of_certify hm).2.claims
  refine ⟨by rw [verify_accepts_iff hm, verify_accepts_iff hm2]; exact acc, fun c1 c2 h1 h2 => ?_⟩
  obtain ⟨-, -, e1, g1⟩ := verify_numerators hm h1
  obtain ⟨-, -, e2, g2⟩ := verify_numerators hm2 h2
  refine ⟨UScalar.eq_imp _ _ ?_, UScalar.eq_imp _ _ ?_⟩
  · have : (c1.energy_numerator.val : ℤ) = c2.energy_numerator.val := by
      rw [e1, e2]; exact es
    exact_mod_cast this
  · have : (c1.gap_numerator.val : ℤ) = c2.gap_numerator.val := by
      rw [g1, g2]; exact gs
    exact_mod_cast this

/-! ## Precedence by constructor order -/

open Navier.HangingFaceFluxSource.Precedence (FirstByRank)

/-- A leaf index below `2^16` as a `u16`. -/
def toU16 (k : ℕ) (hk : k < 2 ^ 16) : U16 := UScalar.ofNatCore k hk

theorem toU16_val {k : ℕ} (hk : k < 2 ^ 16) : (toU16 k hk).val = k :=
  UScalar.ofNatCore_val_eq hk

/-- No first failure is named exactly when every index below `n` passes. -/
theorem firstFail_none_iff {n : ℕ} (hn : n ≤ 64) {P : ℕ → Prop} :
    (∀ m : U16, ¬ FirstFail n P (some m)) ↔ ∀ k < n, P k := by
  classical
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hk := Nat.find_spec hc
    have hmin : ∀ j < Nat.find hc, P j := fun j hj => by
      by_contra hj'
      exact Nat.find_min hc hj ⟨by omega, hj'⟩
    have hb : Nat.find hc < 2 ^ 16 := by omega
    apply h (toU16 _ hb)
    rw [FirstFail, toU16_val]
    exact ⟨hk.1, hk.2, hmin⟩
  · rintro h m ⟨hm, hn', -⟩
    exact hn' (h _ hm)

/-- No first failing claim is named exactly when every claim below `len` holds. -/
theorem firstBadClaim_none_iff {input : Input} (hn : input.len.val ≤ 64) :
    (∀ m s, ¬ FirstBadClaim input (some (m, s))) ↔ ClaimsOK input := by
  classical
  constructor
  · intro h
    by_contra hc
    have hc' : ∃ k, k < input.len.val ∧ ∃ t, ¬ SideValid input k t := by
      unfold ClaimsOK at hc; push Not at hc; exact hc
    have hk := Nat.find_spec hc'
    have hmin : ∀ j < Nat.find hc', ∀ t, SideValid input j t := fun j hj t => by
      by_contra hj'
      exact Nat.find_min hc' hj ⟨by omega, t, hj'⟩
    obtain ⟨hlt, ht⟩ := hk
    have ht' : ∃ r, ∃ t, rank t = r ∧ ¬ SideValid input (Nat.find hc') t := by
      obtain ⟨t, ht⟩ := ht; exact ⟨_, t, rfl, ht⟩
    have hr := Nat.find_spec ht'
    obtain ⟨t, htr, htv⟩ := hr
    have hb : Nat.find hc' < 2 ^ 16 := by omega
    apply h (toU16 _ hb) t
    simp only [FirstBadClaim, toU16_val]
    refine ⟨hlt, htv, fun u hu => ?_, hmin⟩
    by_contra hu'
    exact Nat.find_min ht' (by rw [htr] at hu; exact hu) ⟨u, rfl, hu'⟩
  · rintro h m s ⟨hm, hn', -⟩
    exact hn' (h _ hm s)

@[simp] theorem mesh_rank_over : rt0_mesh.Rt0MeshRefusal.OverCapacity.ctorIdx = 0 := rfl
@[simp] theorem mesh_rank_depth : rt0_mesh.Rt0MeshRefusal.Depth.ctorIdx = 1 := rfl
@[simp] theorem mesh_rank_range (m : U16) : (rt0_mesh.Rt0MeshRefusal.CellRange m).ctorIdx = 2 :=
  rfl
@[simp] theorem mesh_rank_claim (m : U16) (s : Side) :
    (rt0_mesh.Rt0MeshRefusal.SideClaim m s).ctorIdx = 3 := rfl
@[simp] theorem mesh_rank_area : rt0_mesh.Rt0MeshRefusal.AreaMismatch.ctorIdx = 4 := rfl

@[simp] theorem gap_rank_exterior (m : U16) :
    (rt0_mesh.Rt0GapRefusal.NoncanonicalExterior m).ctorIdx = 0 := rfl
@[simp] theorem gap_rank_admitted (m : U16) : (rt0_mesh.Rt0GapRefusal.Inadmissible m).ctorIdx = 1 :=
  rfl
@[simp] theorem gap_rank_dual (m : U16) : (rt0_mesh.Rt0GapRefusal.NoncanonicalDual m).ctorIdx = 2 :=
  rfl
@[simp] theorem gap_rank_guard (m : U16) : (rt0_mesh.Rt0GapRefusal.ResidualRange m).ctorIdx = 3 :=
  rfl
@[simp] theorem gap_rank_excess : rt0_mesh.Rt0GapRefusal.OverExcessBudget.ctorIdx = 4 := rfl
@[simp] theorem gap_rank_relative :
    rt0_mesh.Rt0GapRefusal.InsufficientRelativeEvidence.ctorIdx = 5 := rfl

/-- The check of each certification reason on its own. -/
def CertifyFails (input : Input) : rt0_mesh.Rt0MeshRefusal → Prop
  | .OverCapacity => 64 < input.len.val
  | .Depth => 11 < input.depth.val
  | .CellRange m =>
      FirstFail input.len.val (fun k => InRange input.depth.val (cellOf (leafAt input k).cell))
        (some m)
  | .SideClaim m s => FirstBadClaim input (some (m, s))
  | .AreaMismatch => areaOf input ≠ 4 ^ input.depth.val

/-- The sequential refusal conditions of `MeshRefusal` are the first failure by constructor order
of the checks of `CertifyFails`. -/
theorem meshRefusal_iff_first_by_rank (input : Input) (r : rt0_mesh.Rt0MeshRefusal) :
    MeshRefusal input r ↔
      FirstByRank rt0_mesh.Rt0MeshRefusal.ctorIdx (CertifyFails input) r := by
  unfold FirstByRank
  constructor
  · intro h
    rcases r with _ | _ | m | ⟨m, s⟩ | _ <;> simp only [MeshRefusal] at h
    · exact ⟨h, fun s hs => absurd hs (by cases s <;> simp)⟩
    · refine ⟨h.2, fun s hs => ?_⟩
      rcases s with _ | _ | _ | _ | _ <;> simp at hs
      simp only [CertifyFails]; omega
    · refine ⟨h.2.2, fun s hs => ?_⟩
      rcases s with _ | _ | _ | _ | _ <;> simp at hs <;> simp only [CertifyFails] <;> omega
    · obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨h4, fun s hs => ?_⟩
      rcases s with _ | _ | m' | _ | _ <;> simp at hs <;> simp only [CertifyFails]
      · omega
      · omega
      · exact (firstFail_none_iff h1).2 h3 m'
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      refine ⟨h5, fun s hs => ?_⟩
      rcases s with _ | _ | m' | ⟨m', s'⟩ | _ <;> simp at hs <;> simp only [CertifyFails]
      · omega
      · omega
      · exact (firstFail_none_iff h1).2 h3 m'
      · exact (firstBadClaim_none_iff h1).2 h4 m' s'
  · rintro ⟨fails, passes⟩
    rcases r with _ | _ | m | ⟨m, s⟩ | _ <;> simp only [MeshRefusal, CertifyFails] at fails ⊢
    · exact fails
    · have h0 := passes .OverCapacity (by simp)
      simp only [CertifyFails] at h0
      exact ⟨by omega, fails⟩
    · have h0 := passes .OverCapacity (by simp)
      have h1 := passes .Depth (by simp)
      simp only [CertifyFails] at h0 h1
      exact ⟨by omega, by omega, fails⟩
    · have h0 := passes .OverCapacity (by simp)
      have h1 := passes .Depth (by simp)
      simp only [CertifyFails] at h0 h1
      have cap : input.len.val ≤ 64 := by omega
      exact ⟨cap, by omega, (firstFail_none_iff cap).1 fun m' => passes (.CellRange m') (by simp),
        fails⟩
    · have h0 := passes .OverCapacity (by simp)
      have h1 := passes .Depth (by simp)
      simp only [CertifyFails] at h0 h1
      have cap : input.len.val ≤ 64 := by omega
      exact ⟨cap, by omega, (firstFail_none_iff cap).1 fun m' => passes (.CellRange m') (by simp),
        (firstBadClaim_none_iff cap).1 fun m' s' => passes (.SideClaim m' s') (by simp), fails⟩

/-- `certify_rt0_quadtree` refuses with `r` exactly when the check of `r` fails and the check of
every reason declared before `r` in `Rt0MeshRefusal` passes. -/
theorem certify_refusal_first_by_rank (input : Input) (r : rt0_mesh.Rt0MeshRefusal) :
    rt0_mesh.certify_rt0_quadtree input = ok (.Err r) ↔
      FirstByRank rt0_mesh.Rt0MeshRefusal.ctorIdx (CertifyFails input) r :=
  (certify_refusal_iff input r).trans (meshRefusal_iff_first_by_rank input r)

/-- The check of each verification reason on its own. -/
def VerifyFails (input : Input) (r : Request) : rt0_mesh.Rt0GapRefusal → Prop
  | .NoncanonicalExterior m => FirstFail input.len.val (ExteriorCanonical input r) (some m)
  | .Inadmissible m => FirstFail input.len.val (Admitted input r) (some m)
  | .NoncanonicalDual m => FirstFail input.len.val (DualCanonical input r) (some m)
  | .ResidualRange m => FirstFail input.len.val (InGuard input r) (some m)
  | .OverExcessBudget => ∃ cap, r.budget = .Excess cap ∧ (cap.val : ℤ) < gapSum input r input.len.val
  | .InsufficientRelativeEvidence => ∃ f, r.budget = .Relative f ∧
      (f.val : ℤ) ^ 2 * lowerOf input r < energySum input r input.len.val * 256 ^ 2

/-- The sequential refusal conditions of `GapRefusal` on an input of at most 64 leaves are the
first failure by constructor order of the checks of `VerifyFails`. -/
theorem gapRefusal_iff_first_by_rank {input : Input} (hn : input.len.val ≤ 64) (r : Request)
    (e : rt0_mesh.Rt0GapRefusal) :
    GapRefusal input r e ↔
      FirstByRank rt0_mesh.Rt0GapRefusal.ctorIdx (VerifyFails input r) e := by
  unfold FirstByRank
  have none := fun (P : ℕ → Prop) => (firstFail_none_iff (P := P) hn)
  constructor
  · intro h
    rcases e with m | m | m | m | _ | _ <;> simp only [GapRefusal] at h
    · exact ⟨h, fun s hs => absurd hs (by cases s <;> simp)⟩
    · refine ⟨h.2, fun s hs => ?_⟩
      rcases s with m' | _ | _ | _ | _ | _ <;> simp at hs
      exact (none _).2 h.1 m'
    · refine ⟨h.2.2, fun s hs => ?_⟩
      rcases s with m' | m' | _ | _ | _ | _ <;> simp at hs
      · exact (none _).2 h.1 m'
      · exact (none _).2 h.2.1 m'
    · refine ⟨h.2.2.2, fun s hs => ?_⟩
      rcases s with m' | m' | m' | _ | _ | _ <;> simp at hs
      · exact (none _).2 h.1 m'
      · exact (none _).2 h.2.1 m'
      · exact (none _).2 h.2.2.1 m'
    · refine ⟨h.2.2.2.2, fun s hs => ?_⟩
      rcases s with m' | m' | m' | m' | _ | _ <;> simp at hs
      · exact (none _).2 h.1 m'
      · exact (none _).2 h.2.1 m'
      · exact (none _).2 h.2.2.1 m'
      · exact (none _).2 h.2.2.2.1 m'
    · refine ⟨h.2.2.2.2, fun s hs => ?_⟩
      rcases s with m' | m' | m' | m' | _ | _ <;> simp at hs
      · exact (none _).2 h.1 m'
      · exact (none _).2 h.2.1 m'
      · exact (none _).2 h.2.2.1 m'
      · exact (none _).2 h.2.2.2.1 m'
      · obtain ⟨f, hf, -⟩ := h.2.2.2.2
        rintro ⟨c, hc, -⟩
        rw [hf] at hc; cases hc
  · rintro ⟨fails, passes⟩
    have p1 : 0 < e.ctorIdx → ExtOK input r := fun h =>
      (none _).1 fun m => passes (.NoncanonicalExterior m) (by simpa using h)
    have p2 : 1 < e.ctorIdx → AdmOK input r := fun h =>
      (none _).1 fun m => passes (.Inadmissible m) (by simpa using h)
    have p3 : 2 < e.ctorIdx → DualOK input r := fun h =>
      (none _).1 fun m => passes (.NoncanonicalDual m) (by simpa using h)
    have p4 : 3 < e.ctorIdx → GuardOK input r := fun h =>
      (none _).1 fun m => passes (.ResidualRange m) (by simpa using h)
    rcases e with m | m | m | m | _ | _ <;> simp only [GapRefusal, VerifyFails] at fails ⊢
    · exact fails
    · exact ⟨p1 (by simp), fails⟩
    · exact ⟨p1 (by simp), p2 (by simp), fails⟩
    · exact ⟨p1 (by simp), p2 (by simp), p3 (by simp), fails⟩
    · exact ⟨p1 (by simp), p2 (by simp), p3 (by simp), p4 (by simp), fails⟩
    · exact ⟨p1 (by simp), p2 (by simp), p3 (by simp), p4 (by simp), fails⟩

/-- On a certified mesh, `verify_rt0_gap` refuses with `e` exactly when the check of `e` fails and
the check of every reason declared before `e` in `Rt0GapRefusal` passes. -/
theorem verify_refusal_first_by_rank {input : Input} {mesh : rt0_mesh.Rt0Quadtree}
    (hm : rt0_mesh.certify_rt0_quadtree input = ok (.Ok mesh)) (r : Request)
    (e : rt0_mesh.Rt0GapRefusal) :
    rt0_mesh.verify_rt0_gap mesh r = ok (.Err e) ↔
      FirstByRank rt0_mesh.Rt0GapRefusal.ctorIdx (VerifyFails mesh.input r) e :=
  (verify_refusal_iff hm r e).trans
    (gapRefusal_iff_first_by_rank (certified_of_certify hm).2.capacity r e)

end Navier.HangingFaceFluxSource.RT0Mesh
