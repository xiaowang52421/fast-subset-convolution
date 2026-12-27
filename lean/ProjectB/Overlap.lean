import ProjectB.Rank

/-! General right weights on the size of the intersection. -/
namespace ProjectB.Overlap
open Finset

variable {α R : Type*} [DecidableEq α] [Ring R]

def fold (n : ℕ) (w : ℕ → R) (f g : Finset α → R) (X : Finset α) (j : ℕ) :=
  ∑ k ∈ range (n+1), channel f g X (j+k) * w k

theorem union_channel (f g : Finset α → R) (S : Finset α) (r : ℕ) :
    (∑ M ∈ S.powerset, (-1 : R) ^ #M * channel f g (S \ M) r) =
    ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
      if A ∪ B = S then (if #A + #B = r then f A * g B else 0) else 0 := by
  simp_rw [channel_on_subsets f g _ S (sdiff_subset), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B hb => ?_
  exact missing_sum S (A ∪ B)
    (union_subset (mem_powerset.mp ha) (mem_powerset.mp hb)) _

theorem weighted_union (n : ℕ) (w : ℕ → R) (f g : Finset α → R)
    (S : Finset α) (hs : #S ≤ n) :
    recover (fold n w f g) S =
    ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
      if A ∪ B = S then f A * g B * w #(A ∩ B) else 0 := by
  unfold recover fold
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, union_channel]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  by_cases hu : A ∪ B = S
  · have hc := card_union_add_card_inter A B
    rw [hu] at hc
    have le : #(A ∩ B) ≤ n :=
      (card_le_card (inter_subset_left.trans (mem_powerset.mp ha))).trans hs
    simp only [hu, ite_true, ← hc, Nat.add_left_cancel_iff, ite_mul, zero_mul]
    rw [sum_ite_eq]
    simp [mem_range, le]
  · simp [hu]

end ProjectB.Overlap
