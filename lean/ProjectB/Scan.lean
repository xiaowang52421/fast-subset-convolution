import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Correctness of an erasure scan on arbitrary abelian groups.
    The routing is allowed to depend on the output row. -/
namespace ProjectB.Scan

open Matrix Finset
variable {I J X Y V : Type*} [Fintype I] [DecidableEq I] [Fintype J] [AddCommGroup V]

def packet (E : Matrix J I ℤ) (f : I → X → V) (j : J) : X → V :=
  ∑ i, E j i • f i

/-- A decoder works even if an unselected packet is unavailable at the chosen row. -/
theorem recover (E : Matrix J I ℤ) (D : Matrix I J ℤ) (h : D * E = 1)
    (f : I → X → V) (T : (X → V) →+ (Y → V)) (y : Y)
    (observed : J → V) (i : I)
    (hit : ∀ j, D i j ≠ 0 → observed j = T (packet E f j) y) :
    ∑ j, D i j • observed j = T (f i) y := by
  calc
    _ = ∑ j, D i j • T (packet E f j) y := by
      apply sum_congr rfl
      intro j _
      by_cases e : D i j = 0
      · simp [e]
      · rw [hit j e]
    _ = ∑ k, (D * E) i k • T (f k) y := by
      simp only [packet, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply,
        smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [h]
      simp [Matrix.one_apply, ite_smul]

variable {A B : Type*} [Fintype A] [Fintype B]
/-- On a surviving slice both parts of the separable transform give the full row. -/
theorem two_pass (P : Matrix A A ℤ) (Q : Matrix B B ℤ)
    (f : A → B → V) (a : A) (b : B)
    (kept : B → V) (h : ∀ j, kept j = ∑ i, P a i • f i j) :
    ∑ j, Q b j • kept j = ∑ i, ∑ j, (P a i * Q b j) • f i j := by
  simp only [h, smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm]

end ProjectB.Scan
