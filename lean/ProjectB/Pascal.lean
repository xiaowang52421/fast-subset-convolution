import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Nat.Choose.Vandermonde

/-! An integral dual basis for a consecutive rank interval, including
    the case in which the input rank exceeds the start of the interval.
    We first shift to zero with Vandermonde, so all upper indices are natural. -/
namespace ProjectB.Pascal
open Matrix Finset

def nodes (b a : ℕ) : Matrix (Fin b) (Fin b) ℤ :=
  fun i j => (i.val+a).choose j.val

def shift (b r : ℕ) : Matrix (Fin b) (Fin b) ℤ :=
  fun h j => if h ≤ j then (r.choose (j.val-h.val) : ℤ) else 0

theorem shifted_row (b r u : ℕ) (j : Fin b) :
    (∑ h : Fin b, (u.choose h.val : ℤ) * shift b r h j) =
    ((u+r).choose j.val : ℤ) := by
  let f (k : ℕ) : ℤ := if k ≤ j.val then
    (u.choose k : ℤ) * (r.choose (j.val-k) : ℤ) else 0
  have flat (h : Fin b) : (u.choose h.val : ℤ) * shift b r h j = f h.val := by
    simp only [shift, f, Fin.le_def, mul_ite, mul_zero]
  simp_rw [flat]
  rw [Fin.sum_univ_eq_sum_range f, ← sum_subset (range_mono j.isLt : range (j.val+1) ⊆ range b)
      (f := f) (by
        intro k _ hk
        simp [f, show ¬ k ≤ j.val by simp only [mem_range] at hk; omega])]
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => u.choose i * r.choose k), Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkj : k ≤ j.val := Nat.le_of_lt_succ (mem_range.mp hk)
  simp [f, hkj]

theorem factor (b a : ℕ) : nodes b a = nodes b 0 * shift b a := by
  ext i j
  rw [Matrix.mul_apply]
  simpa [nodes] using (shifted_row b a i.val j).symm

theorem det_nodes (b a : ℕ) : (nodes b a).det = 1 := by
  have lo : (nodes b 0).IsLowerTriangular := by
    intro i j hij
    simp [nodes, Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]
  have hi : (shift b a).IsUpperTriangular := by
    intro i j hij
    simp [shift, not_le.mpr (show j < i from hij)]
  rw [factor, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ lo,
      Matrix.det_of_isUpperTriangular hi]
  simp [nodes, shift]

def decode (b a r : ℕ) : Matrix (Fin b) (Fin b) ℤ :=
  shift b r * (nodes b a).adjugate

theorem selector (b a r : ℕ) (i t : Fin b) (hr : r ≤ i.val+a) :
    (∑ h : Fin b, ((i.val+a-r).choose h.val : ℤ) * decode b a r h t) =
    if i = t then 1 else 0 := by
  unfold decode
  simp_rw [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.sum_mul, shifted_row, Nat.sub_add_cancel hr]
  change (∑ j : Fin b, nodes b a i j * (nodes b a).adjugate j t) = _
  rw [← Matrix.mul_apply, Matrix.mul_adjugate, det_nodes, one_smul, Matrix.one_apply]

end ProjectB.Pascal
