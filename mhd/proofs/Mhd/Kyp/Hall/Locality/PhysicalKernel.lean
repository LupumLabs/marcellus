import Mhd.Kyp.Hall.Locality.WaveStorage
import Mhd.Kyp.Hall.Locality.LiveAverage

/-!
# Spatial kernels and real wave compressions

Averaging a kernel with its alternating and reflected copies costs no
radius. Each operation averages the compressions in two real wave bases.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical
noncomputable section

open Mhd.HallCycle Matrix RadiusBound

abbrev Kernel (m : ℕ) := Fin 4 → Fin 4 → Field m
abbrev Site (m : ℕ) := Fin (2*m)

variable {m R : ℕ} [NeZero (2*m)] {B : Storage m} {l : ℝ}

def Local (R : ℕ) (K : Kernel m) : Prop :=
  ∀ a b t, R < distance (m := m) (a,0) (b,t) → K a b t = 0

def wave (w : Waves m) (i : Site m) (a : Fin 4) : Field m := w.basis a i

def symbol (K : Kernel m) (w : Waves m) (i : Site m) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => ∑ t, K a b t * (wave w i a ⬝ᵥ shift (wave w i b) t)

def Feasible (K : Kernel m) (l : ℝ) : Prop :=
  ∀ (w : Waves m) i, w.s i ≠ 0 → (symbol K w i).IsSymm ∧
    ∀ x, 0 ≤ modePerformance (w.s i) l (symbol K w i) x

theorem wave_norm (w : Waves m) (i : Site m) (a : Fin 4) :
    wave w i a ⬝ᵥ wave w i a = 1 := by
  simpa only [mul_apply,transpose_apply,one_apply_eq,wave,dotProduct] using
    congrArg (fun A => A i i) (w.orthogonal a)

private theorem channel_single (w : Waves m) (i : Site m) (a b : Fin 4) :
    channel (w.embed i (Pi.single b 1)) a = if b = a then wave w i a else 0 := by
  funext j
  change ((w.basis a)ᵀ *ᵥ fun k => (Pi.single i (Pi.single b 1) : Site m → Fin 4 → ℝ) k a) j = _
  by_cases h : b = a <;>
    simp [mulVec,dotProduct,Pi.single_apply,ite_apply,h,wave,eq_comm]

private theorem single_mode (B : Storage m) (w : Waves m) (i : Site m) (a b : Fin 4) :
    w.mode (LiveAverage.mean B *ᵥ w.embed i (Pi.single b 1)) i a =
      symbol (fun c d t => LiveAverage.mean B (c,0) (d,t)) w i a b := by
  have hc (j : Site m) :
      channel (LiveAverage.mean B *ᵥ w.embed i (Pi.single b 1)) a j =
        ∑ t, LiveAverage.mean B (a,0) (b,t) * shift (wave w i b) t j := by
    rw [channel,LiveAverage.convolution,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simp [channel_single]
    · intro k _ hk
      simp [channel_single,Ne.symm hk,shift]
    simp
  change (∑ j, wave w i a j * channel _ a j) = _
  simp only [hc,Finset.mul_sum,symbol,Matrix.of_apply,dotProduct]
  rw [Finset.sum_comm]
  simp only [mul_left_comm (wave _ _ _ _)]

theorem kernel_of_weak (hm : 3 ≤ m) (hr : Radius R B) (hs : LiveSymm B)
    (hw : Weak 0 l B) : ∃ K : Kernel m, Local R K ∧ Feasible K l := by
  let K : Kernel m := fun a b t => LiveAverage.mean B (a,0) (b,t)
  refine ⟨K,fun a b t h => LiveAverage.radius hr (a,0) (b,t) h,?_⟩
  intro w i hi
  obtain ⟨U,hU,ha,hl,hp⟩ := w.compression hm (LiveAverage.symmetric hs) i hi l
  have eq : U = symbol K w i := by
    ext a b
    have e := ha (Pi.single b 1)
    rw [mulVec_single_one] at e
    exact (congrFun e a).trans (single_mode B w i a b)
  rw [← eq]
  exact ⟨hU,fun x => (LiveAverage.weak hw _ (hl x)).trans (hp x)⟩

def sign (a : Fin 4) : ℝ := if a = 0 ∨ a = 2 then 1 else -1

def alt (i : Site m) : ℝ := if i.val%2 = 0 then 1 else -1

omit [NeZero (2*m)] in
theorem alt_add (i j : Site m) : alt (i+j) = alt i * alt j := by
  simp only [alt,Fin.val_add,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
  split_ifs <;> first | omega | norm_num

theorem alt_neg (i : Site m) : alt (-i) = alt i := by
  have h := alt_add (-i) i
  rw [neg_add_cancel] at h
  simp only [alt,Fin.val_zero,Nat.zero_mod,if_true] at h ⊢
  split_ifs at h ⊢ <;> norm_num at *

private def alternating (v : Field m) : Field m := fun j => alt j * v j
private def reflected (v : Field m) : Field m := fun j => v (-j)

private structure Reversal (m : ℕ) [NeZero (2*m)] where
  op : Field m → Field m
  inner : ∀ v z, op v ⬝ᵥ op z = v ⬝ᵥ z
  scale : ∀ a v, op (a • v) = (a : ℝ) • op v
  reverse : ∀ v, C (op v) = -op (C v)

private def Reversal.basis (r : Reversal m) (w : Waves m) : Waves m where
  s := w.s
  f i := r.op (w.f i)
  g i := -r.op (w.g i)
  nonneg := w.nonneg
  magnetic i j := (r.inner _ _).trans (w.magnetic i j)
  velocity i j := by rw [neg_dotProduct,dotProduct_neg,neg_neg,r.inner,w.velocity]
  forward i := by rw [r.reverse,w.forward,r.scale,smul_neg]
  backward i := by
    have hn (z : Field m) : C (-z) = -C z := map_neg (centeredMap m) _
    rw [hn,r.reverse,w.backward,r.scale,neg_neg]

private theorem Reversal.wave_eq (r : Reversal m) (w : Waves m) (i : Site m) (a) :
    wave (r.basis w) i a = sign a • r.op (wave w i a) := by
  unfold wave Waves.basis sign
  split <;> simp [Reversal.basis] <;> rfl

private def reflect : Reversal m where
  op := reflected
  inner v z := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  scale _ _ := rfl
  reverse v := by
    funext j
    simp [C,reflected,sub_eq_add_neg,add_comm]
    ring

private def alternate : Reversal m where
  op := alternating
  inner v z := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [alternating,alt]
    split <;> ring
  scale a v := by funext j; simp [alternating]; ring
  reverse v := by
    have h : alt (1 : Site m) = -1 := by
      simp [alt]
    funext j
    simp only [C,alternating,Pi.neg_apply,sub_eq_add_neg,alt_add,alt_neg,h]
    ring

def reflection (K : Kernel m) : Kernel m := fun a b t => sign a * sign b * K a b (-t)

def parity (K : Kernel m) : Kernel m := fun a b t => sign a * sign b * alt t * K a b t

private theorem symbol_reflection (K : Kernel m) (w : Waves m) (i : Site m) :
    symbol (reflection K) w i = symbol K (reflect.basis w) i := by
  ext a b
  simp only [symbol,Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.neg (Site m)) _ _ ?_
  intro t
  have rev (v : Field m) : shift (reflect.op v) (-t) = reflect.op (shift v t) := by
    funext j
    simp [reflect,reflected,shift,add_comm]
  have sc (v : Field m) (c : ℝ) : shift (c • v) (-t) = c • shift v (-t) := rfl
  simp only [reflection,Equiv.neg_apply,Reversal.wave_eq,sc,rev,smul_dotProduct,
    dotProduct_smul,Reversal.inner,smul_eq_mul]
  ring

private theorem symbol_parity (K : Kernel m) (w : Waves m) (i : Site m) :
    symbol (parity K) w i = symbol K (alternate.basis w) i := by
  ext a b
  simp only [symbol,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro t _
  have rev (v : Field m) : shift (alternate.op v) t = alt t • alternate.op (shift v t) := by
    funext j
    simp [alternate,alternating,shift,alt_add]
    ring
  have sc (v : Field m) (c : ℝ) : shift (c • v) t = c • shift v t := rfl
  simp only [parity,Reversal.wave_eq,sc,rev,smul_dotProduct,dotProduct_smul,
    Reversal.inner,smul_eq_mul]
  ring

theorem Feasible.reflection {K : Kernel m} (h : Feasible K l) :
    Feasible (Physical.reflection K) l := by
  intro w i hi
  rw [symbol_reflection]
  exact h _ _ hi

theorem Feasible.parity {K : Kernel m} (h : Feasible K l) : Feasible (Physical.parity K) l := by
  intro w i hi
  rw [symbol_parity]
  exact h _ _ hi

end
end Mhd.Kyp.Hall.Model.Cycle.Physical
