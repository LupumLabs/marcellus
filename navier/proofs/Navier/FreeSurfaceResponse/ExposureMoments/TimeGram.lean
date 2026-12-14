import Navier.FreeSurfaceResponse.ExposureMoments.TimeTriple
import Navier.Semantics.FreeSurfaceExposureMomentsTime

/-! Power means and the Lagrange Gram of `time.rs`. On a clipped cell `[θ₀, θ₁] ⊆ [0, 1]` the
power mean `M_l = Σ_{j+k=l} θ₁^j θ₀^k / (l + 1)` is the cell mean of `θ^l` by the geometric-sum
identity (or `θ^l` on an empty cell), the Euler and Radau Lagrange polynomials satisfy
`|l_α| ≤ 9/8` on `[0, 1]`, so `|g_α| ≤ 9/8` and `|G_αβ| ≤ 81/64`, and `power_mean` and `gram`
enclose these at Q62. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

open Navier.Semantics.FreeSurfaceExposureMoments (integral_poly powerIntegral)

set_option autoImplicit false

noncomputable section

/-! ### Folded sums -/

theorem list_sum_range (g : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- A fold of interval sums encloses the sum of what each term encloses. -/
theorem foldl_sum_words {α : Type*} {q : ℕ} (l : List α) (f : α → Interval) (g : α → ℝ)
    (h : ∀ a ∈ l, InWords q (f a) (g a)) {init : Interval} {x : ℝ} (hinit : InWords q init x) :
    InWords q (l.foldl (fun acc a => sum acc (f a)) init) (x + (l.map g).sum) := by
  induction l generalizing init x with
  | nil => simpa using hinit
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have := ih (fun b hb => h b (List.mem_cons_of_mem a hb)) (sum_words hinit (h a List.mem_cons_self))
    rwa [add_assoc] at this

theorem finRange_sum (g : Fin 3 → ℝ) : ((List.finRange 3).map g).sum = ∑ i, g i := by
  rw [show List.finRange 3 = [0, 1, 2] by rfl]
  simp [Fin.sum_univ_three]
  ring

/-- A raw `product` lands on the sum of the grids. -/
theorem product_raw_words {p₁ p₂ : ℕ} {a b : Interval} {x y : ℝ} (hx : InWords p₁ a x)
    (hy : InWords p₂ b y) : InWords (p₁ + p₂) (product a b) (x * y) := by
  obtain ⟨x1, x2⟩ := inWords_scaled hx
  obtain ⟨y1, y2⟩ := inWords_scaled hy
  obtain ⟨P1, P2⟩ := product_mem a b x1 x2 y1 y2
  have e : x * 2 ^ p₁ * (y * 2 ^ p₂) = x * y * 2 ^ (p₁ + p₂) := by rw [pow_add]; ring
  rw [e] at P1 P2
  exact inWords_of_scaled P1 P2

/-- Floor and ceiling division by a positive integer. -/
theorem div_words {q : ℕ} {a b : ℤ} {x : ℝ} (h : InWords q (a, b) x) {d : ℤ} (hd : 0 < d) :
    InWords q (floor_div a d, ceil_div b d) (x / d) := by
  obtain ⟨h1, h2⟩ := inWords_scaled h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine inWords_of_scaled ?_ ?_
  · refine (floor_div_le hd).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 hd'.le
  · refine le_trans ?_ (le_ceil_div hd)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h2 hd'.le

/-! ### Power means -/

theorem power_words {θ : ℤ} (h0 : 0 ≤ θ) : ∀ n, InWords 62 (power θ n) (((θ : ℝ) / 2 ^ 62) ^ n)
  | 0 => by norm_num [power, TIME_ONE, InWords]
  | n + 1 => by
    rw [pow_succ]
    exact product_words_words (p₁ := 62) (p₂ := 62) (by rfl) (power_words h0 n) (point_words 62 θ)

/-- The real power mean `Σ_{j ≤ l} θ₁^j θ₀^(l-j) / (l + 1)` of clipped local times. -/
def powerMeanTrue (times : ℤ × ℤ) (l : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (l + 1), ((times.2 : ℝ) / 2 ^ 62) ^ j * ((times.1 : ℝ) / 2 ^ 62) ^ (l - j)) /
    (l + 1)

/-- Clipped local times on `[0, 1]`, ordered. -/
structure Clipped (times : ℤ × ℤ) : Prop where
  start_nonneg : 0 ≤ times.1
  ordered : times.1 ≤ times.2
  stop_le : times.2 ≤ TIME_ONE

theorem clipped_unit {times : ℤ × ℤ} (h : Clipped times) :
    0 ≤ (times.1 : ℝ) / 2 ^ 62 ∧ (times.1 : ℝ) / 2 ^ 62 ≤ (times.2 : ℝ) / 2 ^ 62 ∧
      (times.2 : ℝ) / 2 ^ 62 ≤ 1 := by
  have a : (0 : ℝ) ≤ times.1 := by exact_mod_cast h.start_nonneg
  have b : (times.1 : ℝ) ≤ times.2 := by exact_mod_cast h.ordered
  have c : (times.2 : ℝ) ≤ 2 ^ 62 := by have := h.stop_le; unfold TIME_ONE at this; exact_mod_cast this
  refine ⟨by positivity, div_le_div_of_nonneg_right b (by positivity), ?_⟩
  rw [div_le_one (by positivity)]
  exact c

theorem powerMeanTrue_unit {times : ℤ × ℤ} (h : Clipped times) (l : ℕ) :
    0 ≤ powerMeanTrue times l ∧ powerMeanTrue times l ≤ 1 := by
  obtain ⟨a, b, c⟩ := clipped_unit h
  unfold powerMeanTrue
  have term : ∀ j ∈ Finset.range (l + 1), 0 ≤ ((times.2 : ℝ) / 2 ^ 62) ^ j *
      ((times.1 : ℝ) / 2 ^ 62) ^ (l - j) ∧ ((times.2 : ℝ) / 2 ^ 62) ^ j *
      ((times.1 : ℝ) / 2 ^ 62) ^ (l - j) ≤ 1 := fun j _ =>
    ⟨mul_nonneg (pow_nonneg (a.trans b) _) (pow_nonneg a _), mul_le_one₀ (pow_le_one₀ (a.trans b) c) (by positivity)
      (pow_le_one₀ a (b.trans c))⟩
  have hl : (0 : ℝ) < l + 1 := by positivity
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j hj => (term j hj).1) hl.le
  · rw [div_le_one hl]
    calc _ ≤ ∑ _j ∈ Finset.range (l + 1), (1 : ℝ) := Finset.sum_le_sum fun j hj => (term j hj).2
      _ = l + 1 := by simp

/-- `power_mean` encloses the power mean at Q62. -/
theorem power_mean_words {times : ℤ × ℤ} (h : Clipped times) (l : ℕ) :
    InWords 62 (power_mean times l) (powerMeanTrue times l) := by
  unfold power_mean
  have s := foldl_sum_words (q := 62) (List.range (l + 1))
    (fun j => product_words (power times.2 j) (power times.1 (l - j)) TIME_BITS)
    (fun j => ((times.2 : ℝ) / 2 ^ 62) ^ j * ((times.1 : ℝ) / 2 ^ 62) ^ (l - j))
    (fun j _ => product_words_words (p₁ := 62) (p₂ := 62) (by rfl)
      (power_words (h.start_nonneg.trans h.ordered) j) (power_words h.start_nonneg (l - j)))
    (zero_words 62)
  rw [zero_add, list_sum_range] at s
  have d := div_words s (d := (l : ℤ) + 1) (by positivity)
  refine clamp_words ?_ ?_
  · convert d using 2
    push_cast
    rfl
  · obtain ⟨u0, u1⟩ := powerMeanTrue_unit h l
    rw [abs_of_nonneg u0, TIME_ONE]
    push_cast
    nlinarith

/-- The geometric-sum identity: `(θ₁ - θ₀) M_l = ∫ θ^l`. -/
theorem powerMeanTrue_integral (times : ℤ × ℤ) (l : ℕ) :
    (((times.2 : ℝ) / 2 ^ 62) - (times.1 : ℝ) / 2 ^ 62) * powerMeanTrue times l =
      powerIntegral ((times.1 : ℝ) / 2 ^ 62) ((times.2 : ℝ) / 2 ^ 62) l := by
  unfold powerMeanTrue powerIntegral
  have g := Commute.geom_sum₂_mul (Commute.all ((times.2 : ℝ) / 2 ^ 62) ((times.1 : ℝ) / 2 ^ 62))
    (l + 1)
  have g' : (∑ i ∈ Finset.range (l + 1), ((times.2 : ℝ) / 2 ^ 62) ^ i *
      ((times.1 : ℝ) / 2 ^ 62) ^ (l - i)) * ((times.2 : ℝ) / 2 ^ 62 - (times.1 : ℝ) / 2 ^ 62) =
      ((times.2 : ℝ) / 2 ^ 62) ^ (l + 1) - ((times.1 : ℝ) / 2 ^ 62) ^ (l + 1) := by
    simpa using g
  rw [← g']
  ring

/-! ### The Lagrange basis -/

/-- `l_α (θ) = Σ_j B[α][j] θ^j / 2` for `B` the method's table. -/
def lagrange (stages : ℕ) (alpha : Fin 3) (θ : ℝ) : ℝ :=
  ∑ j : Fin 3, ((basis_of stages alpha j : ℝ) / 2) * θ ^ (j : ℕ)

theorem lagrange_continuous (stages : ℕ) (alpha : Fin 3) : Continuous (lagrange stages alpha) := by
  unfold lagrange
  fun_prop

/-- `|l_α| ≤ 9/8` on `[0, 1]` for Euler and Radau IIA. -/
theorem lagrange_bound (stages : ℕ) (alpha : Fin 3) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |lagrange stages alpha θ| ≤ 9 / 8 := by
  rw [abs_le]
  constructor <;>
    (unfold lagrange basis_of
     split_ifs <;> fin_cases alpha <;> simp [EULER, RADAU, Fin.sum_univ_three] <;>
       nlinarith [sq_nonneg (θ - 1 / 2), sq_nonneg (θ - 2 / 3), sq_nonneg (θ - 1 / 6)])

/-- `g_α = Σ_j B[α][j] M_j / 2`. -/
def gTrue (stages : ℕ) (times : ℤ × ℤ) (alpha : Fin 3) : ℝ :=
  ∑ j : Fin 3, ((basis_of stages alpha j : ℝ) / 2) * powerMeanTrue times j

/-- `G_αβ = Σ_j Σ_k B[α][j] B[β][k] M_(j+k) / 4`. -/
def GTrue (stages : ℕ) (times : ℤ × ℤ) (alpha beta : Fin 3) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3, ((basis_of stages alpha j : ℝ) / 2) * ((basis_of stages beta k : ℝ) / 2) *
    powerMeanTrue times (j + k)

theorem GTrue_symm (stages : ℕ) (times : ℤ × ℤ) (alpha beta : Fin 3) :
    GTrue stages times alpha beta = GTrue stages times beta alpha := by
  unfold GTrue
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm (k : ℕ)]
  ring

/-- On an empty cell the power mean is the power. -/
theorem powerMeanTrue_point {times : ℤ × ℤ} (h : times.1 = times.2) (l : ℕ) :
    powerMeanTrue times l = ((times.1 : ℝ) / 2 ^ 62) ^ l := by
  unfold powerMeanTrue
  rw [h]
  have : ∀ j ∈ Finset.range (l + 1), ((times.2 : ℝ) / 2 ^ 62) ^ j * ((times.2 : ℝ) / 2 ^ 62) ^ (l - j) =
      ((times.2 : ℝ) / 2 ^ 62) ^ l := fun j hj => by
    rw [← pow_add]; congr 1; simp at hj; omega
  rw [Finset.sum_congr rfl this]
  simp
  field_simp

/-- A cell mean of a function bounded by `B` on `[θ₀, θ₁] ⊆ [0, 1]`. -/
theorem mean_bound {f : ℝ → ℝ} (hf : Continuous f) {a b B : ℝ} (hab : a < b)
    (hB : ∀ θ ∈ Set.Icc a b, |f θ| ≤ B) : |(∫ θ in a..b, f θ) / (b - a)| ≤ B := by
  have hd : 0 < b - a := sub_pos.mpr hab
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc |∫ θ in a..b, f θ| ≤ ∫ θ in a..b, |f θ| := intervalIntegral.abs_integral_le_integral_abs hab.le
    _ ≤ ∫ _θ in a..b, B := intervalIntegral.integral_mono_on hab.le
        ((continuous_abs.comp hf).intervalIntegrable _ _) intervalIntegrable_const hB
    _ = B * (b - a) := by simp [mul_comm]

theorem gTrue_integral (stages : ℕ) (times : ℤ × ℤ) (alpha : Fin 3) :
    (((times.2 : ℝ) / 2 ^ 62) - (times.1 : ℝ) / 2 ^ 62) * gTrue stages times alpha =
      ∫ θ in (times.1 : ℝ) / 2 ^ 62..(times.2 : ℝ) / 2 ^ 62, lagrange stages alpha θ := by
  unfold gTrue lagrange
  rw [integral_poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← powerMeanTrue_integral]
  ring

theorem GTrue_integral (stages : ℕ) (times : ℤ × ℤ) (alpha beta : Fin 3) :
    (((times.2 : ℝ) / 2 ^ 62) - (times.1 : ℝ) / 2 ^ 62) * GTrue stages times alpha beta =
      ∫ θ in (times.1 : ℝ) / 2 ^ 62..(times.2 : ℝ) / 2 ^ 62,
        lagrange stages alpha θ * lagrange stages beta θ := by
  unfold GTrue lagrange
  rw [Finset.mul_sum]
  have e : (fun θ : ℝ => (∑ j : Fin 3, ((basis_of stages alpha j : ℝ) / 2) * θ ^ (j : ℕ)) *
      ∑ k : Fin 3, ((basis_of stages beta k : ℝ) / 2) * θ ^ (k : ℕ)) = fun θ =>
      ∑ j : Fin 3, ∑ k : Fin 3, ((basis_of stages alpha j : ℝ) / 2) *
        ((basis_of stages beta k : ℝ) / 2) * θ ^ ((j : ℕ) + k) := by
    funext θ
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]
    ring
  rw [e, intervalIntegral.integral_finsetSum fun j _ => (by fun_prop : Continuous fun θ : ℝ =>
    ∑ k : Fin 3, ((basis_of stages alpha j : ℝ) / 2) * ((basis_of stages beta k : ℝ) / 2) *
      θ ^ ((j : ℕ) + k)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, intervalIntegral.integral_finsetSum fun k _ =>
    (by fun_prop : Continuous fun θ : ℝ => ((basis_of stages alpha j : ℝ) / 2) *
      ((basis_of stages beta k : ℝ) / 2) * θ ^ ((j : ℕ) + k)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, ← powerIntegral, ← powerMeanTrue_integral]
  ring

theorem gTrue_bound (stages : ℕ) {times : ℤ × ℤ} (h : Clipped times) (alpha : Fin 3) :
    |gTrue stages times alpha| ≤ 9 / 8 := by
  obtain ⟨a, b, c⟩ := clipped_unit h
  rcases b.lt_or_eq with hlt | heq
  · have e := gTrue_integral stages times alpha
    rw [show gTrue stages times alpha = (∫ θ in (times.1 : ℝ) / 2 ^ 62..(times.2 : ℝ) / 2 ^ 62,
      lagrange stages alpha θ) / ((times.2 : ℝ) / 2 ^ 62 - (times.1 : ℝ) / 2 ^ 62) by
      rw [eq_div_iff (sub_pos.mpr hlt).ne', mul_comm]; exact e]
    exact mean_bound (lagrange_continuous stages alpha) hlt fun θ hθ =>
      lagrange_bound stages alpha (a.trans hθ.1) (hθ.2.trans c)
  · have ht : times.1 = times.2 := by
      have : (times.1 : ℝ) = times.2 := by
        field_simp at heq; exact heq
      exact_mod_cast this
    unfold gTrue
    simp only [powerMeanTrue_point ht]
    exact lagrange_bound stages alpha a (b.trans c)

theorem GTrue_bound (stages : ℕ) {times : ℤ × ℤ} (h : Clipped times) (alpha beta : Fin 3) :
    |GTrue stages times alpha beta| ≤ 81 / 64 := by
  obtain ⟨a, b, c⟩ := clipped_unit h
  have prod : ∀ θ, 0 ≤ θ → θ ≤ 1 → |lagrange stages alpha θ * lagrange stages beta θ| ≤ 81 / 64 :=
    fun θ h0 h1 => by
      rw [abs_mul]
      calc _ ≤ (9 / 8 : ℝ) * (9 / 8) := mul_le_mul (lagrange_bound stages alpha h0 h1)
            (lagrange_bound stages beta h0 h1) (abs_nonneg _) (by norm_num)
        _ = 81 / 64 := by norm_num
  rcases b.lt_or_eq with hlt | heq
  · have e := GTrue_integral stages times alpha beta
    rw [show GTrue stages times alpha beta = (∫ θ in (times.1 : ℝ) / 2 ^ 62..(times.2 : ℝ) / 2 ^ 62,
      lagrange stages alpha θ * lagrange stages beta θ) /
        ((times.2 : ℝ) / 2 ^ 62 - (times.1 : ℝ) / 2 ^ 62) by
      rw [eq_div_iff (sub_pos.mpr hlt).ne', mul_comm]; exact e]
    exact mean_bound ((lagrange_continuous stages alpha).mul (lagrange_continuous stages beta)) hlt
      fun θ hθ => prod θ (a.trans hθ.1) (hθ.2.trans c)
  · have ht : times.1 = times.2 := by
      have : (times.1 : ℝ) = times.2 := by
        field_simp at heq; exact heq
      exact_mod_cast this
    have : GTrue stages times alpha beta =
        lagrange stages alpha ((times.1 : ℝ) / 2 ^ 62) * lagrange stages beta ((times.1 : ℝ) / 2 ^ 62) := by
      unfold GTrue lagrange
      simp only [powerMeanTrue_point ht]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]
      ring
    rw [this]
    exact prod _ a (b.trans c)

/-! ### `gram` -/

theorem basis_cast_scaled {q : ℕ} {a : Interval} {x : ℝ} (h : InWords q a x) (k : ℤ) :
    InWords q (scaled a k) (k * x) := scaled_words h k

/-- `gram` encloses `g_α` and `G_αβ` at Q62 given enclosed power means. -/
theorem gram_words (stages : ℕ) {times : ℤ × ℤ} (h : Clipped times) {means : ℕ → Interval}
    (hm : ∀ l, InWords 62 (means l) (powerMeanTrue times l)) :
    (∀ alpha, InWords 62 ((gram stages means).mean alpha) (gTrue stages times alpha)) ∧
      ∀ alpha beta, InWords 62 ((gram stages means).pair alpha beta) (GTrue stages times alpha beta) := by
  constructor
  · intro alpha
    simp only [gram]
    refine clamp_words ?_ ?_
    · refine outward_words (q := 62) (s := 1) ?_
      have s := foldl_sum_words (q := 62) (List.finRange 3)
        (fun degree => scaled (means degree.val) (basis_of stages alpha degree))
        (fun degree => (basis_of stages alpha degree : ℝ) * powerMeanTrue times degree)
        (fun degree _ => scaled_words (hm degree.val) _) (zero_words 62)
      rw [zero_add, finRange_sum] at s
      obtain ⟨s1, s2⟩ := inWords_scaled s
      have e : (∑ j : Fin 3, (basis_of stages alpha j : ℝ) * powerMeanTrue times j) * 2 ^ 62 =
          gTrue stages times alpha * 2 ^ (62 + 1) := by
        simp only [gTrue, Finset.sum_mul, pow_succ]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e] at s1 s2
      exact inWords_of_scaled s1 s2
    · have := gTrue_bound stages h alpha
      unfold MEAN_LIMIT
      push_cast
      nlinarith
  · intro alpha beta
    simp only [gram]
    refine clamp_words ?_ ?_
    · refine outward_words (q := 62) (s := 2) ?_
      have inner (j : Fin 3) (init : Interval) (x : ℝ) (hinit : InWords 62 init x) :=
        foldl_sum_words (q := 62) (List.finRange 3)
          (fun k => scaled (means (j.val + k.val)) (basis_of stages alpha j * basis_of stages beta k))
          (fun k => ((basis_of stages alpha j * basis_of stages beta k : ℤ) : ℝ) *
            powerMeanTrue times (j.val + k.val))
          (fun k _ => scaled_words (hm _) _) hinit
      have outer : ∀ (l : List (Fin 3)) (init : Interval) (x : ℝ), InWords 62 init x →
          InWords 62 (l.foldl (fun total j => (List.finRange 3).foldl (fun total k =>
            sum total (scaled (means (j.val + k.val)) (basis_of stages alpha j * basis_of stages beta k)))
            total) init)
            (x + (l.map fun j => ((List.finRange 3).map fun k =>
              ((basis_of stages alpha j * basis_of stages beta k : ℤ) : ℝ) *
                powerMeanTrue times (j.val + k.val)).sum).sum) := by
        intro l
        induction l with
        | nil => intro init x h; simpa using h
        | cons j rest ih =>
          intro init x hinit
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have := ih _ _ (inner j init x hinit)
          rwa [add_assoc] at this
      have s := outer (List.finRange 3) (0, 0) 0 (zero_words 62)
      rw [zero_add, finRange_sum] at s
      simp only [finRange_sum] at s
      obtain ⟨s1, s2⟩ := inWords_scaled s
      have e : (∑ j : Fin 3, ∑ k : Fin 3, ((basis_of stages alpha j * basis_of stages beta k : ℤ) : ℝ) *
          powerMeanTrue times (j.val + k.val)) * 2 ^ 62 =
          GTrue stages times alpha beta * 2 ^ (62 + 2) := by
        simp only [GTrue, Finset.sum_mul, pow_add]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        push_cast
        ring
      rw [e] at s1 s2
      exact inWords_of_scaled s1 s2
    · have := GTrue_bound stages h alpha beta
      unfold GRAM_LIMIT
      push_cast
      nlinarith

end

end Navier.FreeSurfaceResponse.ExposureMoments

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.list_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.list_sum_range

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.foldl_sum_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.foldl_sum_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.finRange_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.finRange_sum

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.product_raw_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.product_raw_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.div_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.div_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.power_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.power_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.clipped_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.clipped_unit

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.powerMeanTrue_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.powerMeanTrue_unit

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.power_mean_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.power_mean_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.powerMeanTrue_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.powerMeanTrue_integral

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.lagrange_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.lagrange_continuous

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.lagrange_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.lagrange_bound

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.GTrue_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.GTrue_symm

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.powerMeanTrue_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.powerMeanTrue_point

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.mean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.mean_bound

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.gTrue_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.gTrue_integral

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.GTrue_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.GTrue_integral

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.gTrue_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.gTrue_bound

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.GTrue_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.GTrue_bound

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.basis_cast_scaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.basis_cast_scaled

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.gram_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.gram_words
