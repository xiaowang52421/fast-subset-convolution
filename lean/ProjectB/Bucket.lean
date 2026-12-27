import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Appendix D. Formal degrees round up along each balanced monomial route.
    The relation below is defined before any truncation. -/
namespace ProjectB.Bucket

def grid (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => grid k i + grid k i / k + 1

lemma exists_grid (k x : ℕ) : ∃ i, x ≤ grid k i := by
  use x
  induction x with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [grid]; exact Nat.succ_le_succ (ih.trans (Nat.le_add_right _ _))

lemma increments (k i s : ℕ) :
    grid k i + s * (grid k i / k + 1) ≤ grid k (i+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h : grid k i ≤ grid k (i+s) := (Nat.le_add_right _ _).trans ih
    have step := Nat.div_le_div_right (c := k) h
    calc
      _ = grid k i + s*(grid k i/k+1) + (grid k i/k+1) := by
        rw [Nat.succ_mul s, Nat.add_assoc (grid k i)]
      _ ≤ grid k (i+s) + (grid k (i+s)/k+1) :=
        Nat.add_le_add ih (Nat.add_le_add_right step 1)
      _ = grid k (i+(s+1)) := by rw [← Nat.add_assoc]; rfl

lemma doubles {k : ℕ} (hk : 0 < k) (i : ℕ) :
    2 * grid k i ≤ grid k (i+k) := by
  apply le_trans _ (increments k i k)
  have h := Nat.div_add_mod (grid k i) k
  have h' := Nat.mod_lt (grid k i) hk
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem grid_count {k : ℕ} (hk : 0 < k) (m : ℕ) :
    2^m ≤ grid k (m*k) := by
  induction m with
  | zero => simp [grid]
  | succ m ih =>
    rw [pow_succ', Nat.succ_mul m k]
    exact (Nat.mul_le_mul_left 2 ih).trans (doubles hk _)

def up (k x : ℕ) : ℕ := grid k (Nat.find (exists_grid k x))

lemma lower (k x : ℕ) : x ≤ up k x :=
  Nat.find_spec (exists_grid k x)

lemma interval (k x : ℕ) (hx : 0 < x) : up k x ≤ x + x/k := by
  unfold up
  generalize hh : Nat.find (exists_grid k x) = i
  cases i with
  | zero => rw [grid]; exact (Nat.succ_le_of_lt hx).trans (Nat.le_add_right _ _)
  | succ i =>
    have hs : i < Nat.find (exists_grid k x) := by omega
    have prev : grid k i < x := lt_of_not_ge (Nat.find_min (exists_grid k x) hs)
    have div : grid k i / k ≤ x/k := Nat.div_le_div_right prev.le
    rw [grid]
    omega

noncomputable def factor (k : ℕ) : ℝ := 1 + 1 / (k : ℝ)

lemma one_le_factor (k : ℕ) : 1 ≤ factor k := by
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem round_bound {k x : ℕ} (hk : 0 < k) (hx : 0 < x) :
    (up k x : ℝ) ≤ factor k * x := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have h : (↑(x/k) : ℝ) ≤ x / (k : ℝ) := by
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast Nat.div_mul_le_self x k
  have t : (↑(up k x) : ℝ) ≤ x + (↑(x/k) : ℝ) := by exact_mod_cast interval k x hx
  unfold factor
  calc
    _ ≤ x + x / (k : ℝ) := t.trans (add_le_add_right h _)
    _ = _ := by field_simp

/-- A leaf of true degree one, a copy at a one-sided branch or a product. -/
inductive Route (k : ℕ) : ℕ → ℕ → ℕ → Prop where
  | leaf : Route k 0 1 1
  | copy {r t a} : Route k r t a → Route k (r+1) t a
  | both {r s t a b} : Route k r s a → Route k r t b →
      Route k (r+1) (s+t) (up k (a+b))

theorem route_bound {k r t d : ℕ} (hk : 0 < k) (h : Route k r t d) :
    0 < t ∧ t ≤ d ∧ (d : ℝ) ≤ factor k ^ r * t := by
  have hf := one_le_factor k
  induction h with
  | leaf => simp
  | @copy r t a _ ih =>
    refine ⟨ih.1,ih.2.1,ih.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hf (by omega)) (by positivity)
  | @both r s t a b _ _ ih jh =>
    refine ⟨by omega,(Nat.add_le_add ih.2.1 jh.2.1).trans (lower _ _),?_⟩
    calc
      _ ≤ factor k * ↑(a+b) := round_bound hk (by omega)
      _ ≤ factor k * (factor k^r * s + factor k^r * t) := by
        rw [Nat.cast_add]
        exact mul_le_mul_of_nonneg_left (add_le_add ih.2.2 jh.2.2) (zero_le_one.trans hf)
      _ = _ := by rw [pow_succ', Nat.cast_add]; ring

theorem growth {k r : ℕ} (hk : 0 < k) (hr : r ≤ k) :
    factor k ^ r ≤ 4 := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hf := one_le_factor k
  have h : factor k ≤ Real.exp (1 / (k : ℝ)) := by
    unfold factor
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ factor k ^ k := pow_le_pow_right₀ hf hr
    _ ≤ Real.exp (1 / (k : ℝ)) ^ k := pow_le_pow_left₀ (zero_le_one.trans hf) h _
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne']
    _ ≤ 4 := by linarith [Real.exp_one_lt_d9]

theorem keep {k r t d u : ℕ} (hk : 0 < k) (hr : r ≤ k) (ht : t ≤ u)
    (h : Route k r t d) : d ≤ 4*u := by
  have bound : (d : ℝ) ≤ 4 * (u : ℝ) :=
    (route_bound hk h).2.2.trans
      (mul_le_mul (growth hk hr) (Nat.cast_le.mpr ht) (by positivity) (by norm_num))
  exact_mod_cast bound

end ProjectB.Bucket
