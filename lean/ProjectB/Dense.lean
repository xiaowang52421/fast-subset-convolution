import ProjectB.Recurrence

/-! The improved scalar recursion in Section 7. At small lengths the
    normalization absorbs the direct algorithm in the base inequality. -/
namespace ProjectB.Dense
open Real ProjectB.Recurrence

noncomputable def weight (x : ℝ) := √(log x)

theorem contract {x y r : ℝ} (hr : 0 ≤ r) (shrink : log x ≤ r^2 * log y) :
    weight x ≤ r * weight y := by
  unfold weight
  apply (sqrt_le_sqrt shrink).trans
  rw [sqrt_mul (sq_nonneg _), sqrt_sq hr]

theorem subpower (C ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → exp (C * weight n) ≤ (n : ℝ) ^ ε := by
  obtain ⟨N,hN⟩ := exists_nat_ge (exp ((|C|/ε)^2))
  refine ⟨N, fun n hn => ?_⟩
  have large := hN.trans (Nat.cast_le.mpr hn)
  have pos := lt_of_lt_of_le (exp_pos _) large
  have hlog := log_le_log (exp_pos _) large
  rw [log_exp] at hlog
  have first := sqrt_le_sqrt hlog
  rw [sqrt_sq (div_nonneg (abs_nonneg _) he.le)] at first
  have h := (le_abs_self C).trans ((div_le_iff₀ he).mp first)
  rw [rpow_def_of_pos pos, exp_le_exp]
  unfold weight
  calc
    _ ≤ (√(log n) * ε) * √(log n) := mul_le_mul_of_nonneg_right h (sqrt_nonneg _)
    _ = log n * ε := by
      rw [mul_right_comm, ← pow_two, sq_sqrt ((sq_nonneg _).trans hlog)]

/-- The same function T works for all fixed positive accuracy parameters. -/
theorem close_normalized (T : ℕ → ℝ) (A r : ℝ)
    (ha : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1)
    (step : ∀ n : ℕ, T n ≤ exp (A * weight n) ∨
      ∃ f : ℕ, f < n ∧ log f ≤ r^2 * log n ∧
        T n ≤ exp (A * weight n) * max 1 (T f)) :
    (∀ n : ℕ, T n ≤ exp (A / (1-r) * weight n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T n ≤ (n : ℝ) ^ ε) := by
  have bound : ∀ n : ℕ, T n ≤ exp (A / (1-r) * weight n) := by
    apply geometric T (fun n => weight n) A r ha hr hr' (fun _ => sqrt_nonneg _)
    intro n
    rcases step n with direct | ⟨f,hf,shrink,work⟩
    · exact Or.inl direct
    · exact Or.inr ⟨f,hf,contract hr shrink,work⟩
  refine ⟨bound,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := ProjectB.Dense.subpower (A / (1-r)) ε he
  exact ⟨N,fun n hn => (bound n).trans (hN n hn)⟩

end ProjectB.Dense
