import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Spectral correction. Only the fixed radix is inverted. -/
namespace ProjectB.Repair

open Matrix
variable {R : Type*} [CommRing R]

def g (p : ℕ) (b y : R) : R := y - b*y*(y^p-1)

theorem binary (b z y : R) (hu : 2*b=1) (hz : z^2=1) :
    g 2 b y - z = (y-z)^2*(-b*(y+2*z)) := by
  unfold g
  linear_combination -(y-z)*hu + b*(2*z-3*y)*hz

theorem ternary (b z y : R) (hu : 3*b=1) (hz : z^3=1) :
    g 3 b y - z = (y-z)^2*(-b*(y^2+2*y*z+3*z^2)) := by
  unfold g
  linear_combination -(y-z)*hu + b*(3*z-4*y)*hz

theorem fixed_row (z p G D X Z : R) (h : G-z = (p-z)^2*D)
    (hrow : p=z ∨ Z=D*((p-z)*X)) :
    G*X - p*Z + z*Z = z*X := by
  rcases hrow with rfl | rfl
  · linear_combination X*h
  · linear_combination X*h

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
/-- Padded supported errors, readout and lift. J indexes the exceptional
    coordinates, I the batch and K the syndrome positions. -/
theorem correct (H : Matrix K I R) (U : Matrix I J R) (L : Matrix J K R)
    (left : L*(H*U)=1) (z : R) (P G D X : I → R) (B : J → R)
    (quad : ∀ i, G i-z = (P i-z)^2*D i)
    (E : J → R) (enc : (fun i => (P i-z)*X i) = U *ᵥ E)
    (spec : ∀ Z : I → R, Uᵀ *ᵥ Z = (fun j => B j*E j) →
      ∀ i, P i=z ∨ Z i=D i*((P i-z)*X i)) :
    let Y := L *ᵥ (H *ᵥ (fun i => (P i-z)*X i))
    let Z := Hᵀ *ᵥ (Lᵀ *ᵥ (fun j => B j*Y j))
    ∀ i, G i*X i - P i*Z i + z*Z i = z*X i := by
  have y : L *ᵥ (H *ᵥ (fun i => (P i-z)*X i)) = E := by
    rw [enc, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, left, one_mulVec]
  dsimp only
  rw [y]
  intro i
  apply fixed_row _ _ _ (D i) _ _ (quad i)
  apply spec
  rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, ← transpose_mul, left, transpose_one,
      one_mulVec]

/-- In the actual decoder U is an inclusion of the listed exceptional rows.
    No restriction is made on how far the exceptional multipliers are from z. -/
theorem selected [DecidableEq I] (H : Matrix K I R) (U : Matrix I J R) (L : Matrix J K R)
    (idx : J ↪ I) (hU : ∀ i j, U i j = if idx j = i then 1 else 0)
    (left : L*(H*U)=1) (z : R) (P G D X : I → R)
    (quad : ∀ i, G i-z = (P i-z)^2*D i)
    (outside : ∀ i, (∀ j, idx j ≠ i) → P i=z) :
    let Y := L *ᵥ (H *ᵥ (fun i => (P i-z)*X i))
    let Z := Hᵀ *ᵥ (Lᵀ *ᵥ (fun j => D (idx j)*Y j))
    ∀ i, G i*X i - P i*Z i + z*Z i = z*X i := by
  let E := fun j => (P (idx j)-z)*X (idx j)
  have enc : (fun i => (P i-z)*X i) = U *ᵥ E := by
    funext i
    by_cases hi : ∃ j, idx j = i
    · obtain ⟨j, rfl⟩ := hi
      simp [Matrix.mulVec, dotProduct, hU, idx.injective.eq_iff, E]
    · push Not at hi
      simp [Matrix.mulVec, dotProduct, hU, hi, outside i hi]
  apply correct H U L left z P G D X (fun j => D (idx j)) quad E enc
  intro Z hp i
  by_cases hi : ∃ j, idx j = i
  · obtain ⟨j, rfl⟩ := hi
    right
    simpa [Matrix.mulVec, dotProduct, hU, E] using congrFun hp j
  · push Not at hi
    exact Or.inl (outside i hi)

end ProjectB.Repair
