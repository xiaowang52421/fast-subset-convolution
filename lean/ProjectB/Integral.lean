import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Denominator clearing and erasure recovery, including change of base ring.
The Bezout coefficients are integers fixed before specialization. -/
namespace ProjectB.Integral
open Matrix Finset

variable {R : Type*} [CommRing R]

theorem cleared_edge (p a c z : R) (e d h : ℕ) (h₁ : e+d ≤ h)
    (hc : p^d * c = a) :
    (a * p^(h-(e+d))) * (p^e*z) = p^h*(c*z) := by
  rw [← hc, show p^h = p^(h-(e+d))*p^e*p^d by
    rw [← pow_add, ← pow_add, Nat.add_assoc, Nat.sub_add_cancel h₁]]
  ring

theorem merge (A B x y : ℤ) (h : x*A + y*B = 1) (z : R) :
    (x : R)*((A : R)*z) + (y : R)*((B : R)*z) = z := by
  have h' := congrArg (Int.castRingHom R) h
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  simpa only [map_add, map_mul, map_one, Int.coe_castRingHom, one_mul] using
    congrArg (fun v : R => v*z) h'

theorem dyadic_ternary (a b : ℕ) :
    ∃ x y : ℤ, x*2^a + y*3^b = 1 := by
  have h : IsCoprime (2:ℤ) 3 := ⟨-1, 1, by decide⟩
  exact h.pow

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem integer_adjugate (V : Matrix I I ℤ) (z : I → R) :
    (Int.castRingHom R).mapMatrix V.adjugate *ᵥ
      ((Int.castRingHom R).mapMatrix V *ᵥ z) = (V.det : R) • z := by
  rw [RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    ← RingHom.map_det]
  rfl

/-- The second packet consists of J coordinates, with j picking the
    coefficient of 1 in each extension element. -/
theorem recover_two (V : Matrix I I ℤ) (B : Matrix J J ℤ)
    (j : I → J) (v : I → R) (w : J → R) (hvw : ∀ i, w (j i) = v i)
    (x y : ℤ) (h : x*V.det + y*B.det = 1) (i : I) :
    (x : R) * ((Int.castRingHom R).mapMatrix V.adjugate *ᵥ
      ((Int.castRingHom R).mapMatrix V *ᵥ v)) i +
    (y : R) * ((Int.castRingHom R).mapMatrix B.adjugate *ᵥ
      ((Int.castRingHom R).mapMatrix B *ᵥ w)) (j i) = v i := by
  rw [integer_adjugate, integer_adjugate, Pi.smul_apply, Pi.smul_apply, hvw]
  exact merge _ _ _ _ h (v i)

omit [Fintype I] in
theorem complement_weight (t u : Finset I) (hu : u ⊆ t) (a : I → R) (i : I) (hi : i ∈ u)
    (w D : R) (h : w * ∏ j ∈ t.erase i, (a i - a j) = D) :
    (w * ∏ j ∈ t \ u, (a i - a j)) *
      ∏ j ∈ u.erase i, (a i - a j) = D := by
  have sub : u.erase i ⊆ t.erase i := erase_subset_erase i hu
  have comp : (t.erase i) \ (u.erase i) = t \ u := by
    ext j
    simp only [mem_sdiff, mem_erase]
    by_cases e : j = i
    · subst j; simp [hi]
    · simp [e]
  rw [mul_assoc, ← comp, prod_sdiff sub, h]

omit [Fintype I] [DecidableEq J] in
theorem transpose_decoder (V : Matrix J I R) (D : Matrix I J R) (h : D*V = 1) :
    Vᵀ*Dᵀ = 1 := by
  rw [← transpose_mul, h, transpose_one]

end ProjectB.Integral
