import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Ranked zeta, product over ranks, and Boolean Möbius recovery.
    The coefficient ring need not be commutative. -/
namespace ProjectB
open Finset

variable {α R : Type*} [DecidableEq α] [Ring R]

def ranked (f : Finset α → R) (X : Finset α) (i : ℕ) : R :=
  ∑ A ∈ X.powerset, if #A = i then f A else 0

def channel (f g : Finset α → R) (X : Finset α) (k : ℕ) : R :=
  ∑ i ∈ range (k+1), ranked f X i * ranked g X (k-i)

def recover (p : Finset α → ℕ → R) (S : Finset α) : R :=
  ∑ M ∈ S.powerset, (-1 : R) ^ #M * p (S \ M) #S

def convolution (f g : Finset α → R) (S : Finset α) : R :=
  ∑ A ∈ S.powerset, f A * g (S \ A)

omit [DecidableEq α] in
lemma channel_expand (f g : Finset α → R) (X : Finset α) (k : ℕ) :
    channel f g X k = ∑ A ∈ X.powerset, ∑ B ∈ X.powerset,
      if #A + #B = k then f A * g B else 0 := by
  simp only [channel, ranked, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp only [mem_range, mul_ite, mul_zero]
  split_ifs <;> first | rfl | omega

lemma missing_sum (S U : Finset α) (hU : U ⊆ S) (z : R) :
    (∑ M ∈ S.powerset, (-1 : R) ^ #M * (if U ⊆ S \ M then z else 0)) =
      if U = S then z else 0 := by
  have filt : S.powerset.filter (fun M => U ⊆ S \ M) = (S \ U).powerset := by
    ext M
    simp only [mem_filter, mem_powerset, subset_sdiff, hU, true_and]
    rw [disjoint_comm]
  have cancel : (∑ M ∈ (S \ U).powerset, (-1 : R) ^ #M) =
      if S \ U = ∅ then (1 : R) else 0 := by
    have e := congrArg (fun x : ℤ => (x : R))
      (sum_powerset_neg_one_pow_card (x := S \ U))
    simpa using e
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, filt, ← sum_mul, cancel]
  simp only [sdiff_eq_empty_iff_subset]
  by_cases h : S ⊆ U
  · simp [Subset.antisymm h hU]
  · have hn : U ≠ S := fun e => h (e ▸ Subset.rfl)
    simp [h, hn]

lemma channel_on_subsets (f g : Finset α → R) (X S : Finset α) (h : X ⊆ S) (k : ℕ) :
    channel f g X k = ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
      if A ∪ B ⊆ X then (if #A + #B = k then f A * g B else 0) else 0 := by
  have filt : S.powerset.filter (fun U => U ⊆ X) = X.powerset := by
    ext U
    simp only [mem_filter, mem_powerset]
    exact ⟨And.right, fun h' => ⟨h'.trans h, h'⟩⟩
  rw [channel_expand, ← filt, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_filter]
  by_cases ha : A ⊆ X
  · simp [Finset.union_subset_iff, ha]
  · simp [Finset.union_subset_iff, ha]

lemma partition_iff {A B S : Finset α} (ha : A ⊆ S) :
    A ∪ B = S ∧ #A + #B = #S ↔ B = S \ A := by
  constructor
  · rintro ⟨he, hc⟩
    have hu := card_union_add_card_inter A B
    rw [he, hc] at hu
    have hi : Disjoint A B := disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (by omega))
    rw [← he, union_sdiff_cancel_left hi]
  · rintro rfl
    exact ⟨union_sdiff_of_subset ha, by rw [add_comm, card_sdiff_add_card_eq_card ha]⟩

theorem ranked_exact (f g : Finset α → R) (S : Finset α) :
    recover (channel f g) S = convolution f g S := by
  unfold recover convolution
  simp_rw [channel_on_subsets f g _ S (sdiff_subset), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm]
  have has := mem_powerset.mp ha
  calc
    _ = ∑ B ∈ S.powerset, if B = S \ A then f A * g B else 0 := by
      refine sum_congr rfl fun B hb => ?_
      rw [missing_sum S (A ∪ B) (union_subset has (mem_powerset.mp hb))]
      simp only [← ite_and, partition_iff has]
    _ = _ := by simp [sum_ite_eq', sdiff_subset]

end ProjectB
