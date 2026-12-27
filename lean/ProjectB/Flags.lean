import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Abel

/-! Off-diagonal coordinates for parallel commutator products. -/
namespace ProjectB.Flags
open Matrix Finset
variable {A I : Type*} [Ring A] [Fintype I]

def bracket (a b : A) := a*b - b*a

theorem separate (X Y : I → A) (comm : ∀ i j, i ≠ j → Commute (X i) (Y j)) :
    bracket (∑ i, X i) (∑ j, Y j) = ∑ i, bracket (X i) (Y i) := by
  classical
  rw [bracket, sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul, ← sum_sub_distrib, sum_eq_single i]
  · rfl
  · intro j _ h
    exact sub_eq_zero.mpr (comm i j (Ne.symm h)).eq
  · simp

abbrev F (A : Type*) := Matrix (Fin 3) (Fin 3) A
def tag (a b : Fin 3) (X : A) : F A := Matrix.single a b X

theorem join (X Y : A) (a b c : Fin 3) (h : c ≠ a) :
    bracket (tag a b X) (tag b c Y) = tag a c (X*Y) := by
  unfold bracket tag
  rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ h, sub_zero]

theorem untag (D Y : A) (h : D*Y-Y*D=Y) :
    bracket (tag 0 1 D) (tag 1 0 Y) +
    bracket (tag 1 2 D) (tag 2 1 Y) +
    bracket (tag 2 0 D) (tag 0 2 Y) =
    tag 0 0 Y + tag 1 1 Y + tag 2 2 Y := by
  unfold bracket tag
  simp only [single_mul_single_same, show D*Y=Y+Y*D from sub_eq_iff_eq_add.mp h,
    single_add]
  abel

theorem rank_difference [DecidableEq I] (w : I → ℤ) (Y : Matrix I I A)
    (h : ∀ i j, Y i j ≠ 0 → w i = 1+w j) :
    let D := diagonal (fun i => (w i : A))
    D * Y - Y * D = Y := by
  dsimp
  ext i j
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  by_cases u : Y i j = 0
  · simp [u]
  · rw [h i j u, Int.cast_add, Int.cast_one, add_mul, one_mul,
        (Int.cast_commute (w j) (Y i j)).eq, add_sub_cancel_right]

theorem floor_step (r k : ℕ) (hk : 0 < k) :
    (((r+k)/k : ℕ) : ℤ) = 1+(r/k : ℕ) := by
  rw [Nat.add_div_right _ hk]
  omega

end ProjectB.Flags
