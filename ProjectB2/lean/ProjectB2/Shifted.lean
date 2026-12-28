import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Coeff

/-! The unit initial coefficient of a minor suffices even with zero divisors. -/

open Polynomial Matrix Finset

namespace Astra.Insert

variable {R : Type*} [CommRing R]

theorem series_regular (u p : R[X]) (h : IsUnit (u.coeff 0)) (hp : u * p = 0) :
    p = 0 := by
  ext n
  rw [coeff_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (fun q : R[X] => q.coeff n) hp
    change (u*p).coeff n = (0 : R[X]).coeff n at hc
    rw [coeff_mul, coeff_zero, sum_eq_single (0,n)] at hc
    · exact h.mul_right_inj.mp (hc.trans (mul_zero (u.coeff 0)).symm)
    · rintro ⟨i,j⟩ hij hne
      have eq : i+j=n := mem_antidiagonal.mp hij
      have hj : j < n := by
        by_contra! hge
        have hi : i=0 := by omega
        exact hne (Prod.ext hi (by dsimp; omega))
      simp [ih j hj]
    · simp

theorem shifted_regular (b : ℕ) (u p : R[X]) (h : IsUnit (u.coeff 0))
    (hp : X ^ b * u * p = 0) : p = 0 := by
  apply series_regular u _ h
  rw [mul_assoc] at hp
  ext n
  rw [← coeff_X_pow_mul (u*p) b n, hp, coeff_zero, coeff_zero]

theorem selected_injective {J : Type*} [DecidableEq J] [Fintype J]
    (A : Matrix J J R[X]) (b : ℕ) (u : R[X]) (h : IsUnit (u.coeff 0))
    (hd : A.det = X ^ b * u) : Function.Injective A.mulVec := by
  intro v w heq
  have hv : A *ᵥ (v - w) = 0 := by rw [mulVec_sub, heq, sub_self]
  have hc := congrArg A.adjugate.mulVec hv
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero, hd] at hc
  apply sub_eq_zero.mp
  funext i
  exact shifted_regular b u _ h (congrFun hc i)

end Astra.Insert
