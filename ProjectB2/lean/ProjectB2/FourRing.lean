import ProjectB2.Four
import ProjectB2.Blocks

namespace Astra.Four

private theorem sum_table {α : Type} (l : List α) (z : α → ℤ) :
    (l.map z).sum = ∑ g : Fin l.length, z (l.get g) := by
  conv => lhs; rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
  rfl

/-- A three-factor decomposition, with exactly 36 terms, of the tensor
indexed by four-bit masks. No field axiom or exclusion of zero divisors. -/
theorem rank36 (R : Type*) [CommRing R] (h : IsUnit (768 : R)) :
    ∃ A B C : Fin 36 → Fin 16 → R, ∀ i j k : Fin 16,
      (∑ g : Fin 36, A g i * B g j * C g k) =
        if triple i j k then 1 else 0 := by
  let e : Fin 36 ≃ Fin certificate.length := finCongr length_certificate.symm
  let D (g : Fin 36) := certificate.get (e g)
  refine ⟨fun g i => ((D g).a.getD i.val 0 : ℤ),
          fun g i => ((D g).b.getD i.val 0 : ℤ),
          fun g i => (((D g).c.getD i.val 0 : ℤ) : R) * ↑(h.unit⁻¹),
          fun i j k => ?_⟩
  have hh := exact i j k
  rw [sum_table, ← Equiv.sum_comp e] at hh
  have hv := congrArg (Int.cast (R := R)) hh
  simp only [Int.cast_sum,Int.cast_mul,apply_ite Int.cast,Int.cast_ofNat,Int.cast_zero] at hv
  simp only [← mul_assoc, ← Finset.sum_mul]
  dsimp only [D]
  rw [hv]
  split
  · exact h.mul_val_inv
  · exact zero_mul _

end Astra.Four
