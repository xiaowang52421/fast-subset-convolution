import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
A rank certificate for a matrix of pairings, with blocks indexed by a family
of finite types. Individual determinants can be checked after specializing
at different points of an integral domain.
-/

open Finset Matrix

namespace Astra

variable {ι J G R : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype G]

theorem lower_of_blocks [CommRing R] [IsDomain R]
    {F : ι → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (U : Matrix (Sigma F) G R) (V : Matrix G (Sigma F) R)
    (D : ∀ i, Matrix (F i) (F i) R)
    (diag : ∀ i a b, (U * V) ⟨i,a⟩ ⟨i,b⟩ = D i a b)
    (off : ∀ i j, i ≠ j → ∀ a b, (U * V) ⟨i,a⟩ ⟨j,b⟩ = 0)
    (nd : ∀ i, (D i).det ≠ 0) : (∑ i, Fintype.card (F i)) ≤ Fintype.card G := by
  let φ := algebraMap R (FractionRing R)
  let E : ∀ i, Matrix (F i) (F i) (FractionRing R) := fun i => φ.mapMatrix (D i)
  have hE (i : ι) : IsUnit (E i).det := by
    rw [isUnit_iff_ne_zero, show E i = φ.mapMatrix (D i) from rfl, ← RingHom.map_det]
    exact mt IsFractionRing.to_map_eq_zero_iff.mp (nd i)
  have hUV : U * V = blockDiagonal' D := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j
    · subst j
      rw [blockDiagonal'_apply_eq, diag]
    · rw [blockDiagonal'_apply_ne D a b h, off i j h]
  have hprod : (U.map φ) * (V.map φ) = blockDiagonal' E := by
    rw [← Matrix.map_mul, hUV, Matrix.blockDiagonal'_map _ _ (map_zero φ)]
    rfl
  have hfull : IsUnit (blockDiagonal' E) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    refine Matrix.det_ne_zero_of_left_inverse (B := blockDiagonal' (fun i => (E i)⁻¹)) ?_
    rw [← Matrix.blockDiagonal'_mul]
    have heq : (fun i => (E i)⁻¹ * E i) = (1 : ∀ i, Matrix (F i) (F i) (FractionRing R)) :=
      funext fun i => Matrix.nonsing_inv_mul _ (hE i)
    rw [heq, Matrix.blockDiagonal'_one]
  rw [← hprod] at hfull
  rw [← Fintype.card_sigma, ← Matrix.rank_of_isUnit _ hfull]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end Astra
