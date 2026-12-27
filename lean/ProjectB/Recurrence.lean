import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Scalar closing argument for the normalized recurrence in Section 7.
    The unshifted natural-log potential is only used above a fixed cutoff.
    This file does not assign costs to the gates of the generator. -/
namespace ProjectB.Recurrence
open Real

noncomputable def psi (x : ℝ) := √(log x * log (log x))

theorem contraction (x y r : ℝ) (hr : 0 ≤ r)
    (hx : 1 ≤ log x) (hxy : log x ≤ log y) (shrink : log x ≤ r^2 * log y) :
    psi x ≤ r * psi y := by
  have hx' : 0 < log x := lt_of_lt_of_le zero_lt_one hx
  have hy : 0 ≤ log (log y) := log_nonneg (hx.trans hxy)
  unfold psi
  calc
    _ ≤ √((r^2 * log y) * log (log y)) := by
      exact sqrt_le_sqrt (mul_le_mul shrink (log_le_log hx' hxy)
        (log_nonneg hx) (hx'.le.trans shrink))
    _ = _ := by rw [mul_assoc, sqrt_mul (sq_nonneg r), sqrt_sq hr]

/-- The exponent accumulates a geometric sum, including the base case. -/
theorem geometric (T W : ℕ → ℝ) (A r : ℝ) (ha : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1)
    (hw : ∀ n, 0 ≤ W n)
    (step : ∀ n, T n ≤ exp (A * W n) ∨
      ∃ f < n, W f ≤ r * W n ∧ T n ≤ exp (A * W n) * max 1 (T f)) (n : ℕ) :
    T n ≤ exp (A / (1-r) * W n) := by
  have den : 0 < 1-r := by linarith
  have coeff : 0 ≤ A / (1-r) := div_nonneg ha den.le
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases step n with base | ⟨f,hf,shrink,recursion⟩
    · refine base.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (hw n)))
      exact (le_div_iff₀ den).mpr (by nlinarith)
    · have h : max 1 (T f) ≤ exp (A / (1-r) * W f) :=
        max_le (one_le_exp (mul_nonneg coeff (hw f))) (ih f hf)
      apply (recursion.trans (mul_le_mul_of_nonneg_left h (exp_nonneg _))).trans
      rw [← exp_add, exp_le_exp]
      calc
        _ ≤ A * W n + (A / (1-r)) * (r * W n) :=
          add_le_add_right (mul_le_mul_of_nonneg_left shrink coeff) _
        _ = A / (1-r) * W n := by field_simp; ring

theorem log_sqrt_bound (y : ℝ) (h : 0 < y) : log y ≤ 2 * √y := by
  have b := log_le_sub_one_of_pos (sqrt_pos_of_pos h)
  rw [log_sqrt h.le] at b
  linarith

theorem small (x C ε : ℝ) (he : 0 < ε)
    (hx : 0 < x) (large : 1 ≤ log x) (h : 2*C^2/ε^2 ≤ √(log x)) :
    exp (C * psi x) ≤ x ^ ε := by
  have pos : 0 < log x := lt_of_lt_of_le zero_lt_one large
  have aux := (div_le_iff₀ (by positivity : 0 < ε^2)).mp h
  have sq : C^2 * log (log x) ≤ ε^2 * log x := by
    calc
      _ ≤ C^2 * (2 * √(log x)) :=
        mul_le_mul_of_nonneg_left (log_sqrt_bound (log x) pos) (sq_nonneg C)
      _ = 2*C^2 * √(log x) := by ring
      _ ≤ √(log x) * ε^2 * √(log x) :=
        mul_le_mul_of_nonneg_right aux (sqrt_nonneg _)
      _ = _ := by rw [mul_right_comm, ← pow_two, sq_sqrt pos.le, mul_comm]
  rw [rpow_def_of_pos hx, exp_le_exp]
  have sq' : (C * psi x)^2 ≤ (log x * ε)^2 := by
    unfold psi
    rw [mul_pow, sq_sqrt (mul_nonneg pos.le (log_nonneg large))]
    nlinarith [mul_le_mul_of_nonneg_left sq pos.le]
  nlinarith [mul_pos pos he]

/-- The threshold is chosen once for each inequality. The program is unchanged. -/
theorem subpower (C ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → exp (C * psi n) ≤ (n : ℝ) ^ ε := by
  let t := 2*C^2/ε^2
  obtain ⟨N,hN⟩ := exists_nat_ge (exp (max 1 (t^2)))
  refine ⟨N, fun n hn => ?_⟩
  have bound := hN.trans (Nat.cast_le.mpr hn)
  have pos : 0 < (n : ℝ) := lt_of_lt_of_le (exp_pos _) bound
  have hlog := log_le_log (exp_pos _) bound
  rw [log_exp] at hlog
  apply small n C ε he pos ((le_max_left _ _).trans hlog)
  have ht : 0 ≤ t := by unfold t; positivity
  have hh := sqrt_le_sqrt ((le_max_right _ _).trans hlog)
  rwa [sqrt_sq ht] at hh

/-- A single normalized work function obeying the stated recursion has
    a subpower bound. The choice of the child may depend on n. -/
theorem close_normalized (T : ℕ → ℝ) (A r : ℝ)
    (ha : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1)
    (step : ∀ n : ℕ, T n ≤ exp (A * psi n) ∨
      ∃ f : ℕ, f < n ∧ 1 ≤ log f ∧ log f ≤ log n ∧ log f ≤ r^2 * log n ∧
        T n ≤ exp (A * psi n) * max 1 (T f)) :
    (∀ n : ℕ, T n ≤ exp (A / (1-r) * psi n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T n ≤ (n : ℝ) ^ ε) := by
  have bound : ∀ n : ℕ, T n ≤ exp (A / (1-r) * psi n) := by
    apply geometric T (fun n => psi n) A r ha hr hr' (fun _ => sqrt_nonneg _)
    intro n
    rcases step n with direct | ⟨f,hf,cut,mono,shrink,work⟩
    · exact Or.inl direct
    · exact Or.inr ⟨f,hf,contraction _ _ r hr cut mono shrink,work⟩
  refine ⟨bound,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := subpower (A / (1-r)) ε he
  exact ⟨N,fun n hn => (bound n).trans (hN n hn)⟩

end ProjectB.Recurrence
