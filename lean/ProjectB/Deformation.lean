import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The two finite arguments used by the deformation construction. -/
namespace ProjectB.Deformation

variable {S : Type*} [Monoid S]

lemma repeat_period (u : S) (i d : ℕ) (he : u^i = u^(i+d)) (k : ℕ) :
    u^i = u^(i+d*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      u^i = u^(i+d) := he
      _ = u^i * u^d := pow_add _ _ _
      _ = u^(i+d*k) * u^d := congrArg (fun z => z * u^d) ih
      _ = _ := by rw [← pow_add, Nat.mul_succ, Nat.add_assoc]

theorem factorial_projection [Fintype S] (u : S) (Q : ℕ) (bound : Fintype.card S ≤ Q) :
    u^Q.factorial * u^Q.factorial = u^Q.factorial := by
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Q+1) => u^k.val) (by rw [Fintype.card_fin]; omega)
  have pair : ∃ a b : ℕ, a < b ∧ b ≤ Q ∧ u^a = u^b := by
    have hne := Fin.val_ne_of_ne hij
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i.val, j.val, h, by omega, e⟩
    · exact ⟨j.val, i.val, h, by omega, e.symm⟩
  obtain ⟨a,b,hab,hb,eab⟩ := pair
  have hle : a ≤ Q.factorial := by
    have h := Nat.le_of_dvd (Nat.factorial_pos Q)
      (Nat.dvd_factorial (show 0 < b by omega) hb)
    omega
  have he : u^a = u^(a+(b-a)) := by rwa [Nat.add_sub_of_le hab.le]
  have hp : u^a = u^(a+Q.factorial) := by
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < b-a by omega) (show b-a ≤ Q by omega)
    rw [hk]
    exact repeat_period u a (b-a) he k
  have z := congrArg (fun v => u^(Q.factorial-a) * v) hp
  rw [← pow_add, ← pow_add, ← Nat.add_assoc, Nat.sub_add_cancel hle, pow_add] at z
  exact z.symm

open Finset

theorem drop_filter {α : Type*} (s : Finset α) (cost : α → ℕ) (keep : α → Bool)
    (positive : ∀ i ∈ s, 0 < cost i) :
    (∑ i ∈ s, if keep i then cost i else 0) = ∑ i ∈ s, cost i ↔
      ∀ i ∈ s, keep i = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have p := positive x (mem_insert_self _ _)
    have prev := ih (fun i hi => positive i (mem_insert_of_mem hi))
    have le : (∑ i ∈ s, if keep i then cost i else 0) ≤ ∑ i ∈ s, cost i := by
      exact Finset.sum_le_sum (fun i _ => by split <;> omega)
    rw [sum_insert hx, sum_insert hx, forall_mem_insert]
    cases h : keep x with
    | true => simpa using prev
    | false => simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]; omega

end ProjectB.Deformation
