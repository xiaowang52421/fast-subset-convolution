import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! Erasure recovery from one fixed polynomial certificate.
    All remainder identities are over commutative rings, including rings
    with zero divisors. Integer divisibility is a setup operation. -/
namespace ProjectB.Interpolation
open Polynomial Finset

variable {I R : Type*} [DecidableEq I] [CommRing R]
variable (a : I → R) (s t : Finset I) (u : I → R)

noncomputable def Q (a : I → R) (s : Finset I) : R[X] := ∏ i ∈ s, (X - C (a i))

noncomputable def weight (a : I → R) (s : Finset I) (u : I → R) : R[X] :=
  ∑ i ∈ s, C (u i) * Q a (s.erase i)

noncomputable def tree (a : I → R) (s t : Finset I) (u : I → R) (Y : R[X]) : R[X] :=
  ∑ i ∈ t, C (u i * (Q a (s \ t)).eval (a i) * Y.eval (a i)) * Q a (t.erase i)

omit [DecidableEq I] in
theorem monic_Q : (Q a s).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))

omit [DecidableEq I] in
theorem deg_Q [Nontrivial R] : (Q a s).natDegree = s.card := by
  unfold Q
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
  simp

lemma factors (ht : t ⊆ s) (i : I) (hi : i ∈ t) :
    Q a (s.erase i) = Q a (s \ t) * Q a (t.erase i) := by
  have h : s.erase i \ t.erase i = s \ t := by
    ext j
    by_cases e : j = i
    · subst j; simp [hi]
    · simp [e]
  unfold Q
  rw [← h, prod_sdiff (erase_subset_erase i ht)]

theorem erase_congruence (ht : t ⊆ s) (Y : R[X]) :
    Q a t ∣ weight a s u * Y - tree a s t u Y := by
  unfold weight tree
  rw [← sum_sdiff ht, add_mul, add_sub_assoc, sum_mul, sum_mul, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro i hi
    have h : t ⊆ s.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hi).2 (e ▸ hj), ht hj⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (prod_dvd_prod_of_subset t _ _ h) _) _
  · apply dvd_sum
    intro i hi
    let P := C (u i) * Q a (s \ t) * Y
    have h : (X - C (a i)) ∣ P - C (P.eval (a i)) := X_sub_C_dvd_sub_C_eval
    obtain ⟨W, hw⟩ := h
    use W
    rw [factors a s t ht i hi]
    have split : Q a t = (X - C (a i)) * Q a (t.erase i) :=
      (mul_prod_erase t _ hi).symm
    rw [split, mul_right_comm (X-C (a i)), ← hw]
    simp only [P, eval_mul, eval_C]
    ring

theorem recover [Nontrivial R] (ht : t ⊆ s) (Y H : R[X]) (D : R)
    (hY : Y.natDegree < t.card) (cert : weight a s u = 1 + C D * H) :
    (tree a s t u Y - H * (C D * Y)) %ₘ Q a t = Y := by
  have hm := monic_Q a t
  have small : Y.degree < (Q a t).degree := degree_lt_degree (by rwa [deg_Q])
  have h : Q a t ∣ tree a s t u Y - H * (C D * Y) - Y := by
    rw [show tree a s t u Y - H * (C D * Y) - Y = -(weight a s u * Y - tree a s t u Y) by
      rw [cert]; ring]
    exact dvd_neg.mpr (erase_congruence a s t u ht Y)
  exact (modByMonic_eq_of_dvd_sub hm h).trans ((modByMonic_eq_self_iff hm).mpr small)

end ProjectB.Interpolation
