import ProjectB.Interpolation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A single correction polynomial exists when the node differences are
units modulo a scalar D. D is not required to be regular in the base ring. -/
namespace ProjectB.Interpolation
open Polynomial Finset
variable {I R : Type*} [DecidableEq I] [CommRing R]

theorem lagrange_unit (a u : I → R) (s : Finset I) (hs : s.Nonempty)
    (units : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (a i - a j))
    (weights : ∀ i ∈ s, u i * ∏ j ∈ s.erase i, (a i - a j) = 1) :
    weight a s u = 1 := by
  nontriviality R
  have roots : ∀ i ∈ s, X - C (a i) ∣ weight a s u - 1 := by
    intro i hi
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_one, sub_eq_zero, weight, eval_finsetSum,
      sum_eq_single_of_mem i hi]
    · simpa [Q, eval_prod] using weights i hi
    · intro j hj hne
      rw [eval_mul, Q, eval_prod, prod_eq_zero (show i ∈ s.erase j from
        mem_erase.mpr ⟨hne.symm, hi⟩) (by simp), mul_zero]
  have div : Q a s ∣ weight a s u - 1 := by
    apply prod_dvd_of_coprime _ roots
    intro i hi j hj hne
    obtain ⟨z, hz⟩ := (units i hi j hj hne).exists_right_inv
    refine ⟨-C z, C z, ?_⟩
    change -C z * (X - C (a i)) + C z * (X - C (a j)) = 1
    have H := congrArg (fun x => (C x : R[X])) hz
    rw [map_mul, map_sub, map_one] at H
    rw [← H]
    ring
  by_contra h
  have lower := (monic_Q a s).natDegree_le_of_dvd (sub_ne_zero.mpr h) div
  rw [deg_Q] at lower
  have upper : (weight a s u).natDegree ≤ s.card - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by rw [deg_Q, card_erase_of_mem hi])
  have test := natDegree_sub_le (weight a s u) 1
  rw [natDegree_one] at test
  have pos := card_pos.mpr hs
  omega

variable (a : I → R) (s : Finset I) (D : R)

theorem fixed_certificate (hs : s.Nonempty)
    (good : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      IsUnit (Ideal.Quotient.mk (Ideal.span {D}) (a i - a j))) :
    ∃ (u : I → R) (H : R[X]), weight a s u = 1 + C D * H := by
  classical
  let π := Ideal.Quotient.mk (Ideal.span {D})
  have units : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (π (a i) - π (a j)) := by
    intro i hi j hj h
    rw [← map_sub]
    exact good i hi j hj h
  have inverses : ∀ i, ∃ v : R, i ∈ s →
      π v * ∏ j ∈ s.erase i, (π (a i) - π (a j)) = 1 := by
    intro i
    by_cases hi : i ∈ s
    · have hprod : IsUnit (∏ j ∈ s.erase i, (π (a i) - π (a j))) := by
        apply IsUnit.prod_iff.mpr
        intro j hj
        exact units i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      obtain ⟨z,hz⟩ := hprod.exists_right_inv
      obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨v,fun _ => by rw [show π v = z from hv, mul_comm, hz]⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose u hu using inverses
  have small : Polynomial.map π (weight a s u - 1) = 0 := by
    have h := lagrange_unit (fun i => π (a i)) (fun i => π (u i)) s hs units hu
    rw [Polynomial.map_sub, Polynomial.map_one, sub_eq_zero]
    simpa only [weight, Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h
  have dvd : C D ∣ weight a s u - 1 := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    rw [← coeff_map, small, coeff_zero]
  obtain ⟨H,h⟩ := dvd
  exact ⟨u,H,by rw [← h, add_sub_cancel]⟩

end ProjectB.Interpolation
