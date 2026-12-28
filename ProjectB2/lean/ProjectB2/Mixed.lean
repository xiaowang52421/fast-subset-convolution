import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Algebra behind the flag transfer, the moving-coordinate insertion
and the single-jet degree test of Appendix I. -/

open Matrix Finset

namespace Astra.Mixed

theorem flag_transfer {R : Type*} [Ring R] (A B x y : R)
    (h : B * A = 1) (h' : A * B = 1) :
    let v := -y + A * x
    let w := x - B * v
    (v + A * w, w) = (A * x, B * y) := by
  have hw : x - B * (-y + A * x) = B * y := by
    rw [mul_add, mul_neg, ← mul_assoc B A, h, one_mul,
        add_comm (-(B*y)), ← sub_eq_add_neg, sub_sub_cancel]
  dsimp only
  rw [hw]
  rw [← mul_assoc A B, h', one_mul, add_comm (-y), add_assoc, neg_add_cancel, add_zero]

variable {R J T : Type*} [CommRing R] [Fintype J] [DecidableEq J] [Fintype T]

theorem moved_axis (P Q : Matrix J J R) (h : P * Q = 1)
    (K : T → R) (f : J → T → R) (i j l : J) :
    (∑ a, ∑ b, P i a * K b * (Q a l * ∑ x, P j x * f x b)) =
      if i = l then ∑ b, ∑ x, K b * (P j x * f x b) else 0 := by
  have entry : ∑ a, P i a * Q a l = if i = l then 1 else 0 := by
    rw [← Matrix.mul_apply, h, Matrix.one_apply]
  rw [sum_comm]
  have aux : ∀ b, (∑ a, P i a * K b * (Q a l * ∑ x, P j x * f x b)) =
      (if i = l then (1:R) else 0) * ∑ x, K b * (P j x * f x b) := by
    intro b
    rw [← entry, sum_mul, ← mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  simp_rw [aux]
  by_cases hi : i = l <;> simp [hi]

theorem shift_test (D a b r d e : ℕ)
    (ha : a ≤ D) (hb : b ≤ D) (hdrop : a+b = r+d+e) :
    D-a + (D-b) + d = 2*D-r ↔ e = 0 := by
  omega

end Astra.Mixed
