import ProjectB.Flags

/-! Matrix-unit extraction and the ancestor selector in the tree construction.
    The coefficient ring may itself consist of noncommuting clock matrices. -/
namespace ProjectB.Transfer
open Matrix Finset ProjectB.Flags

variable {A I : Type*} [Ring A] [Fintype I] [DecidableEq I]

theorem sandwich (P : Matrix I I A) (a h t : I) :
    Matrix.single a h 1 * P * Matrix.single t a 1 = Matrix.single a a (P h t) := by
  ext i j
  simp only [Matrix.mul_apply, single_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    one_mul, mul_one]
  by_cases hi : a = i
  · subst i
    by_cases hj : a = j
    · subst j
      simp
    · simp [hj]
  · simp [hi]

theorem restore (P : Matrix I I A) (h t : I) :
    (∑ a : I, Matrix.single a h 1 * P * Matrix.single t a 1) =
      diagonal (fun _ => P h t) := by
  simp_rw [sandwich]
  ext i j
  rw [Matrix.sum_apply, diagonal_apply, sum_eq_single i]
  · simp [single_apply]
  · intro k _ hki
    simp [hki]
  · simp

theorem selector (x y : I) (h : x ≠ y) (v : A) :
    bracket (Matrix.single x y 1 : Matrix I I A) (Matrix.single y y v) =
      Matrix.single x y v := by
  unfold bracket
  rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ h.symm, sub_zero, one_mul]

/-- The selector also works when many leaves map to the same ancestor. -/
theorem ancestor {J V : Type*} [Fintype J] [Fintype V]
    (parent : J → V) (P : V → A) (C Y : J → A)
    (same : ∀ j, bracket (P (parent j)) (C j) = Y j)
    (apart : ∀ j v, v ≠ parent j → Commute (P v) (C j)) :
    bracket (∑ v, P v) (∑ j, C j) = ∑ j, Y j := by
  classical
  rw [bracket, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_eq_single (parent j)]
  · exact same j
  · intro v _ hne
    exact sub_eq_zero.mpr (apart j v hne).eq
  · simp

end ProjectB.Transfer
