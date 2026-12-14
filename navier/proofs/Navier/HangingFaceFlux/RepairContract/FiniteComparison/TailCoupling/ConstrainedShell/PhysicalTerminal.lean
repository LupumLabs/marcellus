import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.MovingQuotient
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.LocalFloor
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.Metric

/-! The four terminal coefficient strips in the measured five-cell Legendre field. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalTerminal

open MovingQuotient RangeCertificate RectangularSweep Finset

abbrev Index (k : ℕ) := Fin 5 × Fin 4 × Fin (k+1)
abbrev Coeff (k : ℕ) := Index k → ℝ

/-- The four disjoint strips in packet order are a, b, c and d. Here p = k+1. -/
def slot (k : ℕ) : Index k → Slot k
  | (c,s,j) => (packetCellToSweep c, ![Sum.inl (Fin.last (k+1), j),
      Sum.inl (j.castSucc, Fin.last k), Sum.inr (j, Fin.last (k+1)),
      Sum.inr (Fin.last k, j.castSucc)] s)

theorem slot_injective (k : ℕ) : Function.Injective (slot k) := by
  rintro ⟨c,s,j⟩ ⟨c',s',j'⟩ h
  have hc : c = c' := packetCellToSweep.injective (congrArg Prod.fst h)
  subst c'
  have he := congrArg Prod.snd h
  fin_cases s <;> fin_cases s' <;> simp [slot] at he ⊢ <;> simp_all
  · exact Fin.castSucc_ne_last _ he.1.symm
  · exact Fin.castSucc_ne_last _ he.2.symm

/-- Extension by zero on the rest of the compact physical slot layout. -/
def insert (k : ℕ) : Coeff k →ₗ[ℝ] (Slot k → ℝ) where
  toFun x t := if h : ∃ a, slot k a = t then x h.choose else 0
  map_add' x y := by funext t; dsimp; split <;> simp
  map_smul' c x := by funext t; dsimp; split <;> simp

@[simp] theorem insert_slot {k : ℕ} (x : Coeff k) (i : Index k) : insert k x (slot k i) = x i := by
  have h : ∃ a, slot k a = slot k i := ⟨i,rfl⟩
  change (if h : ∃ a, slot k a = slot k i then x h.choose else 0) = _
  rw [dif_pos h, slot_injective k h.choose_spec]

theorem insert_off {k : ℕ} (x : Coeff k) {s : Slot k} (h : ¬ ∃ i, slot k i = s) : insert k x s = 0 :=
  dif_neg h

def field (k : ℕ) : Coeff k →ₗ[ℝ] PatchField := (evaluate k).comp (insert k)

theorem basis_single {k : ℕ} (s : Slot k) : evaluate k (Pi.single s 1) = basisField s := by
  simp [evaluate, Fintype.linearCombination_apply_single]

theorem coordinate_inner {k : ℕ} (x : Slot k → ℝ) (s : Slot k) :
    inner ℝ (basisField s) (evaluate k x) = (slotMass s : ℝ) * x s := by
  rw [real_inner_comm, ← basis_single, evaluate_inner, massPair, dotProduct_single_one]

/-- Reading physical Legendre moments recovers precisely the finite coefficients. -/
def read (k : ℕ) : PatchField →ₗ[ℝ] Coeff k := LinearMap.pi fun i =>
  (slotMass (slot k i) : ℝ)⁻¹ • (innerSL ℝ (basisField (slot k i))).toLinearMap

@[simp] theorem read_field {k : ℕ} (x : Coeff k) : read k (field k x) = x := by
  funext i
  change (slotMass (slot k i) : ℝ)⁻¹ * inner ℝ (basisField (slot k i)) (evaluate k (insert k x)) = _
  rw [coordinate_inner, insert_slot, inv_mul_cancel_left₀ (by exact_mod_cast (slotMass_pos _).ne')]

theorem field_injective (k : ℕ) : Function.Injective (field k) :=
  Function.LeftInverse.injective (read_field (k := k))

theorem norm_diagonal {k : ℕ} (x : Coeff k) :
    ‖field k x‖^2 = ∑ i, (slotMass (slot k i) : ℝ) * (x i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (evaluate k (insert k x)) (evaluate k (insert k x)) = _
  rw [evaluate_inner, massPair, dotProduct]
  let f (s : Slot k) := (slotMass s : ℝ) * insert k x s * insert k x s
  calc
    ∑ s, f s = ∑ s ∈ univ.image (slot k), f s := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro s _ hs
      have hz : ¬ ∃ i, slot k i = s := by simpa using hs
      simp [f, insert_off x hz]
    _ = _ := by
      rw [sum_image (fun i _ j _ he => slot_injective k he)]
      simp [f, sq, mul_assoc]

def cap (k : ℕ) (u : Patch) : Coeff k
  | (c,s,j) => ![u.a c j, u.b c j, u.c c j, u.d c j] s

def raw {k : ℕ} (x : Coeff k) : Patch where
  a c j := if h : j<k+1 then x (c,0,⟨j,h⟩) else 0
  b c j := if h : j<k+1 then x (c,1,⟨j,h⟩) else 0
  c c j := if h : j<k+1 then x (c,2,⟨j,h⟩) else 0
  d c j := if h : j<k+1 then x (c,3,⟨j,h⟩) else 0

@[simp] theorem cap_raw {k : ℕ} (x : Coeff k) : cap k (raw x) = x := by
  funext ⟨c,s,j⟩
  fin_cases s <;> simp [cap, raw, Nat.le_of_lt_succ j.isLt]

theorem raw_cap_agrees (k : ℕ) (u : Patch) : Patch.AgreesBelow (k+1) u (raw (cap k u)) := by
  constructor <;> intro c j hj <;> simp [raw, cap, Nat.le_of_lt_succ hj]

private theorem packet_zero (c : Fin 5) : packetCellToSweep c = 0 ↔ c = 0 := by
  fin_cases c <;> decide

private theorem slot_mass (k : ℕ) (c : Fin 5) (s : Fin 4) (j : Fin (k+1)) :
    (slotMass (slot k (c,s,j)) : ℝ) = (if c=0 then 1 else 1/4 : ℝ) /
      ((if s=0 ∨ s=2 then 2*((k+1:ℕ):ℝ)+1 else 2*((k+1:ℕ):ℝ)-1) * (2*(j:ℝ)+1)) := by
  fin_cases s <;> simp [slot, slotMass, degrees, packet_zero, apply_ite] <;>
    congr 1 <;> ring

theorem norm_cap (k : ℕ) (u : Patch) : ‖field k (cap k u)‖^2 = u.mass (k+1) := by
  rw [norm_diagonal]
  simp only [Index, Fintype.sum_prod_type, Fin.sum_univ_four, Patch.mass]
  apply sum_congr rfl
  intro c _
  have term (s : Fin 4) :
      (∑ j : Fin (k+1), (slotMass (slot k (c,s,j)):ℝ) * cap k u (c,s,j)^2) =
       (if c=0 then 1 else 1/4 : ℝ) * ∑ j ∈ range (k+1),
        (![u.a c j,u.b c j,u.c c j,u.d c j] s)^2 /
          ((if s=0 ∨ s=2 then 2*((k+1:ℕ):ℝ)+1 else 2*((k+1:ℕ):ℝ)-1) * (2*(j:ℝ)+1)) := by
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    rw [slot_mass]
    simp only [cap, div_eq_mul_inv]
    ring
  rw [term,term,term,term]
  let S (v : ℕ → ℝ) (w : ℝ) := ∑ j ∈ range (k+1), v j^2 / (w*(2*(j:ℝ)+1))
  let a : ℝ := if c=0 then 1 else 1/4
  let U := 2*((k+1:ℕ):ℝ)+1
  let L := 2*((k+1:ℕ):ℝ)-1
  change a*S (u.a c) U + a*S (u.b c) L + a*S (u.c c) U + a*S (u.d c) L =
    a*((S (u.a c) U + S (u.d c) L) + (S (u.c c) U + S (u.b c) L))
  ring

theorem norm_raw {k : ℕ} (x : Coeff k) : ‖field k x‖^2 = (raw x).mass (k+1) := by
  simpa only [cap_raw] using norm_cap k (raw x)

def oldSlot (n : ℕ) : Slot n → Slot (n+1)
  | (c,.inl (i,j)) => (c,.inl (i.castSucc,j.castSucc))
  | (c,.inr (i,j)) => (c,.inr (i.castSucc,j.castSucc))

theorem basis_old (n : ℕ) (s : Slot n) : basisField (oldSlot n s) = basisField s := by
  obtain ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ := s <;> rfl

private theorem disjoint_slots (n : ℕ) (a : Index (n+1)) (s : Slot n) : slot (n+1) a ≠ oldSlot n s := by
  obtain ⟨c,r,j⟩ := a
  obtain ⟨e, ⟨i,l⟩ | ⟨i,l⟩⟩ := s <;> intro he <;> have h := congrArg Prod.snd he <;>
    fin_cases r <;> simp [slot, oldSlot] at h
  all_goals first | exact Fin.castSucc_ne_last _ h.1.symm | exact Fin.castSucc_ne_last _ h.2.symm

private theorem slot_cover (n : ℕ) (s : Slot (n+1)) :
    (∃ i, slot (n+1) i = s) ∨ ∃ j, oldSlot n j = s := by
  obtain ⟨c, ⟨i,j⟩ | ⟨i,j⟩⟩ := s
  · by_cases hi : i = Fin.last (n+2)
    · exact Or.inl ⟨(packetCellToSweep.symm c,0,j), by simp [slot,hi]⟩
    · obtain ⟨a,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      by_cases hj : j = Fin.last (n+1)
      · exact Or.inl ⟨(packetCellToSweep.symm c,1,a), by simp [slot,hj]⟩
      · obtain ⟨b,rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        exact Or.inr ⟨(c,.inl (a,b)),rfl⟩
  · by_cases hj : j = Fin.last (n+2)
    · exact Or.inl ⟨(packetCellToSweep.symm c,2,i), by simp [slot,hj]⟩
    · obtain ⟨b,rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      by_cases hi : i = Fin.last (n+1)
      · exact Or.inl ⟨(packetCellToSweep.symm c,3,b), by simp [slot,hi]⟩
      · obtain ⟨a,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        exact Or.inr ⟨(c,.inr (a,b)),rfl⟩

private theorem old_orthogonal_iff (n : ℕ) (x : Slot (n+1) → ℝ) :
    evaluate (n+1) x ∈ (evaluate n).rangeᗮ ↔ ∀ j, x (oldSlot n j) = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h j
    have hi := h (basisField j) ⟨Pi.single j 1,basis_single j⟩
    rw [← basis_old n j, real_inner_comm, coordinate_inner] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast (slotMass_pos _).ne')
  · rintro h _ ⟨a,rfl⟩
    rw [show evaluate n a = ∑ j, a j • basisField j from Fintype.linearCombination_apply .., inner_sum]
    apply sum_eq_zero
    intro j _
    rw [real_inner_smul_right, ← basis_old n j, real_inner_comm, coordinate_inner, h, mul_zero, mul_zero]

/-- The image is the entire physical terminal shell, in the fixed broken L² space. -/
theorem range_field (n : ℕ) :
    (field (n+1)).range = (evaluate (n+1)).range ⊓ (evaluate n).rangeᗮ := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨insert _ x,rfl⟩, (old_orthogonal_iff n _).2 fun j => insert_off x fun ⟨i,he⟩ =>
      disjoint_slots n i j he⟩
  · rintro _ ⟨⟨x,rfl⟩,ho⟩
    have hz := (old_orthogonal_iff n x).1 ho
    refine ⟨fun i => x (slot _ i), congrArg (evaluate (n+1)) ?_⟩
    funext s
    rcases slot_cover n s with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact insert_slot _ _
    · exact (insert_off _ fun ⟨i,he⟩ => disjoint_slots n i j he).trans (hz j).symm

private def moment (n : ℕ) (c : Fin 5) (s : Fin 4) (j : Fin (n+2)) : PatchField →ₗ[ℝ] ℝ :=
  (LinearMap.proj (c,s,j)).comp (read (n+1))

/-- The four local quotients read from actual physical Legendre moments, with p=n+2. -/
def trace (n : ℕ) : PatchField →ₗ[ℝ] LocalQuotients ℝ := LinearMap.pi fun c =>
  LinearMap.pi ![moment n c 1 0, moment n c 3 0,
    moment n c 1 1 - (3/(2*((n+2:ℕ):ℝ)+1)) • moment n c 2 0,
    moment n c 3 1 - (3/(2*((n+2:ℕ):ℝ)+1)) • moment n c 0 0]

theorem trace_field_cap (n : ℕ) (u : Patch) :
    trace n (field (n+1) (cap (n+1) u)) = u.trace (n+2) (by omega) := by
  ext c s
  fin_cases s <;> simp [trace, moment, cap, Patch.trace, smul_eq_mul] <;> ring

theorem insert_cap_first (n : ℕ) (u : Patch) (c : Fin 5) (i : Fin (n+3)) (j : Fin (n+2)) :
    insert (n+1) (cap _ u) (packetCellToSweep c,.inl (i,j)) =
      if i.val=n+2 then u.a c j else if j.val=n+1 then u.b c i else 0 := by
  by_cases hi : i=Fin.last (n+2)
  · subst i
    change insert _ _ (slot _ (c,0,j)) = _
    simp [cap]
  · obtain ⟨i,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    have hlow : i.val ≠ n+2 := by omega
    by_cases hj : j=Fin.last (n+1)
    · subst j
      change insert _ _ (slot _ (c,1,i)) = _
      simp [cap,hlow]
    · obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      change insert _ _ (oldSlot n (packetCellToSweep c,.inl (i,j))) = _
      rw [insert_off _ (fun ⟨a,he⟩ => disjoint_slots n a _ he)]
      simp [hlow, show j.val ≠ n+1 by omega]

theorem insert_cap_second (n : ℕ) (u : Patch) (c : Fin 5) (i : Fin (n+2)) (j : Fin (n+3)) :
    insert (n+1) (cap _ u) (packetCellToSweep c,.inr (i,j)) =
      if j.val=n+2 then u.c c i else if i.val=n+1 then u.d c j else 0 := by
  by_cases hj : j=Fin.last (n+2)
  · subst j
    change insert _ _ (slot _ (c,2,i)) = _
    simp [cap]
  · obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    have hlow : j.val ≠ n+2 := by omega
    by_cases hi : i=Fin.last (n+1)
    · subst i
      change insert _ _ (slot _ (c,3,j)) = _
      simp [cap,hlow]
    · obtain ⟨i,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      change insert _ _ (oldSlot n (packetCellToSweep c,.inr (i,j))) = _
      rw [insert_off _ (fun ⟨a,he⟩ => disjoint_slots n a _ he)]
      simp [hlow, show i.val ≠ n+1 by omega]

open RectangularSweep.Reflection (square)

def side (c : Fin 5) : ℝ := (square (packetCellToSweep c)).side

private theorem area_side (c : Fin 5) : (if c=0 then 1 else 1/4 : ℝ) = (side c)^2 := by
  fin_cases c <;> first | (change (1:ℝ) = 1^2; norm_num) | (change (1/4:ℝ) = (1/2)^2; norm_num)

def xmode {k : ℕ} (c : Fin 5) (i : Fin (k+2)) (j : Fin (k+1)) : PatchField :=
  basisField (packetCellToSweep c,.inl (i,j))

def ymode {k : ℕ} (c : Fin 5) (i : Fin (k+1)) (j : Fin (k+2)) : PatchField :=
  basisField (packetCellToSweep c,.inr (i,j))

theorem inner_xmode (n : ℕ) (u : Patch) (c : Fin 5) (i : Fin (n+3)) (j : Fin (n+2)) :
    inner ℝ (xmode c i j) (field (n+1) (cap _ u)) =
      side c ^ 2 / ((2*(i:ℝ)+1)*(2*(j:ℝ)+1)) *
        (if i.val=n+2 then u.a c j else if j.val=n+1 then u.b c i else 0) := by
  change inner ℝ (basisField _) (evaluate (n+1) _) = _
  rw [coordinate_inner, insert_cap_first]
  congr 1
  rw [← area_side]
  by_cases h : c = 0 <;> simp [slotMass, degrees, packet_zero, h]

theorem inner_ymode (n : ℕ) (u : Patch) (c : Fin 5) (i : Fin (n+2)) (j : Fin (n+3)) :
    inner ℝ (ymode c i j) (field (n+1) (cap _ u)) =
      side c ^ 2 / ((2*(i:ℝ)+1)*(2*(j:ℝ)+1)) *
        (if j.val=n+2 then u.c c i else if i.val=n+1 then u.d c j else 0) := by
  change inner ℝ (basisField _) (evaluate (n+1) _) = _
  rw [coordinate_inner, insert_cap_second]
  congr 1
  rw [← area_side]
  by_cases h : c = 0 <;> simp [slotMass, degrees, packet_zero, h]

open Polynomial

/-- The polynomial convention in the recurrence agrees with the physical evaluation. -/
theorem increasingMode_eval (n : ℕ) (t : ℝ) : (Strip.increasingMode n).eval t = mode n t := by
  have hf : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ := Subsingleton.elim _ _
  have he := Polynomial.shiftedLegendre_eval_symm n (1-t)
  simpa [Strip.increasingMode, EndpointRecovery.mode, EndpointRecovery.rescale, mode,
    PhysicalRTk.legendre, Polynomial.map_map, aeval_def, hf, eval_map] using he.symm

def bubble (i : ℕ) : ℝ[X] := Strip.increasingMode (i+2) - Strip.increasingMode i

theorem bubble_derivative (i : ℕ) :
    (bubble i).derivative = (2*(2*(i:ℝ)+3)) • Strip.increasingMode (i+1) := by
  have he : bubble i = C (-2*(-1:ℝ)^i) * EndpointRecovery.rescale 1
      (EndpointRecovery.primitiveMode (i+1)) := by
    apply Polynomial.funext
    intro z
    simp [bubble, Strip.increasingMode, EndpointRecovery.rescale, EndpointRecovery.mode,
      EndpointRecovery.primitiveMode, EndpointRecovery.previous, smul_eq_C_mul, pow_succ]
    ring
  rw [he, derivative_C_mul, EndpointRecovery.rescale_primitive_derivative]
  simp only [Strip.increasingMode, EndpointRecovery.weight, Nat.cast_add, Nat.cast_one,
    div_one, smul_eq_C_mul, pow_succ, ← mul_assoc, ← C_mul]
  congr 2
  ring

/-- Physical rotated gradient of J_(i+2)(s) J_(j+2)(t) on the indicated original cell. -/
def rotBubble (n : ℕ) (c : Fin 5) (i j : Fin (n+1)) : PatchField :=
  (2*(2*(j:ℝ)+3)/side c) • (xmode c i.succ.succ j.succ - xmode c i.castSucc.castSucc j.succ) -
    (2*(2*(i:ℝ)+3)/side c) • (ymode c i.succ j.succ.succ - ymode c i.succ j.castSucc.castSucc)

theorem rotBubble_off_cell (n : ℕ) (c : Fin 5) (i j : Fin (n+1)) {e : Cell}
    (h : e ≠ packetCellToSweep c) : rotBubble n c i j e = 0 := by
  have off (s : Component (n+1)) : basisField (packetCellToSweep c,s) e = 0 :=
    basisField_off_cell (packetCellToSweep c,s) h
  simp [rotBubble, xmode, ymode, PiLp.sub_apply, PiLp.smul_apply, off]

open MeasureTheory

/-- Almost everywhere on its physical cell the field is the two signed partial derivatives
of the tensor bubble, with the inverse side from the coordinate change. -/
theorem rotBubble_on_cell (n : ℕ) (c : Fin 5) (i j : Fin (n+1)) :
    let e := packetCellToSweep c
    let s := fun z : ℂ => (z.re - (square e).left) / side c
    let t := fun z : ℂ => (z.im - (square e).bottom) / side c
    (rotBubble n c i j e : ℂ → ℂ) =ᵐ[volume.restrict (square e).cell] fun z =>
      ⟨(bubble i).eval (s z) * (bubble j).derivative.eval (t z) / side c,
       -(bubble i).derivative.eval (s z) * (bubble j).eval (t z) / side c⟩ := by
  let e := packetCellToSweep c
  let a := xmode c i.succ.succ j.succ e
  let b := xmode c i.castSucc.castSucc j.succ e
  let f := ymode c i.succ j.succ.succ e
  let g := ymode c i.succ j.castSucc.castSucc e
  let h := 2*(2*(j:ℝ)+3)/side c
  let k := 2*(2*(i:ℝ)+3)/side c
  change (⇑(h • (a-b) - k • (f-g)) : ℂ → ℂ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_sub (h • (a-b)) (k • (f-g)), Lp.coeFn_smul h (a-b),
    Lp.coeFn_smul k (f-g), Lp.coeFn_sub a b, Lp.coeFn_sub f g,
    basisField_on_cell (k := n+1) (e,.inl (i.succ.succ,j.succ)),
    basisField_on_cell (k := n+1) (e,.inl (i.castSucc.castSucc,j.succ)),
    basisField_on_cell (k := n+1) (e,.inr (i.succ,j.succ.succ)),
    basisField_on_cell (k := n+1) (e,.inr (i.succ,j.castSucc.castSucc))] with z hz hx hy hx' hy' ha hb hf hg
  simp only [Pi.sub_apply, Pi.smul_apply] at hz hx hy hx' hy'
  change a z = _ at ha
  change b z = _ at hb
  change f z = _ at hf
  change g z = _ at hg
  rw [hz,hx,hy,hx',hy',ha,hb,hf,hg]
  rw [bubble_derivative, bubble_derivative]
  apply Complex.ext <;>
    simp [cellMode, degrees, componentAxis, bubble, increasingMode_eval,
      Complex.real_smul, h, k, side, e] <;> ring

private def residual (n : ℕ) (a d : ℕ → ℝ) (j : Fin (n+1)) : ℝ :=
  a (j.val+1)/(2*((n+2:ℕ):ℝ)+1) + d j/(2*(j:ℝ)+1) -
    (if j.val=n then 0 else d (j.val+2)/(2*((j.val+2:ℕ):ℝ)+1))

theorem bubble_moment (n : ℕ) (u : Patch) (c : Fin 5) (i j : Fin (n+1)) :
    inner ℝ (rotBubble n c i j) (field (n+1) (cap _ u)) = 2*side c *
      ((if i.val=n then residual n (u.a c) (u.d c) j else 0) -
       (if j.val=n then residual n (u.c c) (u.b c) i else 0)) := by
  have hside : side c ≠ 0 := (square (packetCellToSweep c)).side_pos.ne'
  simp only [rotBubble, inner_sub_left, real_inner_smul_left, inner_xmode, inner_ymode,
    Fin.val_succ, Fin.val_castSucc, Nat.add_assoc, Nat.reduceAdd]
  have hi : i.val ≠ n+2 := by omega
  have hj : j.val ≠ n+2 := by omega
  by_cases ei : i.val=n <;> by_cases ej : j.val=n <;>
    simp [residual, hi, hj, ei, ej, Nat.cast_add] <;>
    field_simp [hside] <;> ring

def LocalRows (p : ℕ) (u : Patch) : Prop := ∀ c,
  Recurrence p (u.a c) (u.d c) ∧ Recurrence p (u.c c) (u.b c) ∧
    (u.a c (p-1) - u.c c (p-1)) / (2*(p:ℝ)+1) =
      (u.b c (p-2) - u.d c (p-2)) / (2*(p:ℝ)-3)

/-- The measured rotated tensor-bubble tests give both recurrence chains and the corner. -/
theorem bubble_kernel (n : ℕ) (u : Patch) :
    (∀ c i j, inner ℝ (rotBubble n c i j) (field (n+1) (cap _ u)) = 0) ↔ LocalRows (n+2) u := by
  have ri (a d : ℕ → ℝ) (j : Fin (n+1)) (hj : j.val ≠ n) :
      residual n a d j = 0 ↔ a (j.val+1)/(2*((n+2:ℕ):ℝ)+1) =
        d (j.val+2)/(2*((j.val+2:ℕ):ℝ)+1) - d j/(2*(j:ℝ)+1) := by
    rw [residual, if_neg hj]
    constructor <;> intro h <;> linarith
  have corner (c : Fin 5) : residual n (u.a c) (u.d c) (Fin.last n) =
       residual n (u.c c) (u.b c) (Fin.last n) ↔
       (u.a c (n+1)-u.c c (n+1))/(2*((n+2:ℕ):ℝ)+1) =
         (u.b c n-u.d c n)/(2*((n+2:ℕ):ℝ)-3) := by
    simp only [residual, Fin.val_last, if_true, sub_zero, sub_div]
    rw [show 2*((n+2:ℕ):ℝ)-3 = 2*(n:ℝ)+1 by push_cast; ring]
    constructor <;> intro h <;> linarith
  have reduced (c : Fin 5) (i j : Fin (n+1)) :
      inner ℝ (rotBubble n c i j) (field (n+1) (cap _ u)) = 0 ↔
      (if i.val=n then residual n (u.a c) (u.d c) j else 0) =
      (if j.val=n then residual n (u.c c) (u.b c) i else 0) := by
    have hs : (2:ℝ)*side c ≠ 0 := mul_ne_zero (by norm_num) (square (packetCellToSweep c)).side_pos.ne'
    rw [bubble_moment, mul_eq_zero, or_iff_right hs, sub_eq_zero]
  constructor
  · intro h c
    refine ⟨fun j hj => ?_, fun i hi => ?_, (corner c).1 ?_⟩
    · let s : Fin (n+1) := ⟨j,by omega⟩
      have he := (reduced c (Fin.last n) s).1 (h ..)
      apply (ri _ _ s (by dsimp [s]; omega)).1
      simpa [s,show j ≠ n by omega] using he
    · let s : Fin (n+1) := ⟨i,by omega⟩
      have he := (reduced c s (Fin.last n)).1 (h ..)
      apply (ri _ _ s (by dsimp [s]; omega)).1
      simpa [s,show i ≠ n by omega] using he.symm
    · simpa using (reduced c (Fin.last n) (Fin.last n)).1 (h ..)
  · intro h c i j
    obtain ⟨ha,hb,hc⟩ := h c
    apply (reduced c i j).2
    by_cases hi : i.val=n <;> by_cases hj : j.val=n
    · have ei : i = Fin.last n := Fin.ext hi
      have ej : j = Fin.last n := Fin.ext hj
      simpa [ei,ej] using (corner c).2 hc
    · simpa [hi,hj] using (ri _ _ j hj).2 (ha j (by omega))
    · simpa [hi,hj] using ((ri _ _ i hi).2 (hb i (by omega))).symm
    · simp [hi,hj]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.PhysicalTerminal
