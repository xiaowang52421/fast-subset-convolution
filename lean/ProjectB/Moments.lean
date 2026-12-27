import ProjectB.Rank

/-! The first short-step computation in Section 8, with no scalar division.
    The coefficient objects only need addition. -/
namespace ProjectB.Moments
open Finset
variable {ι A : Type*} [DecidableEq ι] [AddCommMonoid A]

def zeta (f : Finset ι → A) (s : Finset ι) : A :=
  ∑ a ∈ s.powerset, f a

def step (h : ℕ) (g : Finset ι → A) (s : Finset ι) : A :=
  ∑ t ∈ s.powersetCard h, g (s \ t)

/-- A fixed subset a is counted once for every h-subset of its complement. -/
theorem short_moments (f : Finset ι → A) (s : Finset ι) (h : ℕ) :
    step h (zeta f) s = ∑ a ∈ s.powerset, (#s - #a).choose h • f a := by
  unfold step zeta
  have inner (t : Finset ι) : (s \ t).powerset =
      s.powerset.filter (fun a => a ⊆ s \ t) := by
    ext a
    simp only [mem_powerset, mem_filter]
    exact ⟨fun ha => ⟨ha.trans sdiff_subset, ha⟩, And.right⟩
  simp_rw [inner, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have filt : (s.powersetCard h).filter (fun t => a ⊆ s \ t) =
      (s \ a).powersetCard h := by
    ext t
    simp only [mem_filter, mem_powersetCard, subset_sdiff, mem_powerset.mp ha, true_and]
    rw [disjoint_comm (a := a)]
    exact and_right_comm
  rw [← sum_filter, filt, sum_const, card_powersetCard, card_sdiff_of_subset (mem_powerset.mp ha)]

/-- Reindex by input rank. The original order of addition is immaterial. -/
theorem grouped (f : Finset ι → A) (s : Finset ι) (h : ℕ) :
    step h (zeta f) s =
      ∑ j ∈ range (#s+1), (#s-j).choose h • (∑ a ∈ s.powersetCard j, f a) := by
  rw [short_moments]
  have map : ∀ a ∈ s.powerset, #a ∈ range (#s+1) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp ha)))
  rw [← sum_fiberwise_of_maps_to map]
  refine sum_congr rfl fun j _ => ?_
  have filt : s.powerset.filter (fun a => #a = j) = s.powersetCard j := by
    ext a
    simp [mem_powersetCard]
  rw [filt]
  let b := (#s - j).choose h
  have unfold_sum (x : A) : b • x = ∑ _i ∈ range b, x := by rw [sum_const, card_range]
  change _ = b • _
  rw [unfold_sum, sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [(mem_powersetCard.mp ha).2]
  exact unfold_sum (f a)

end ProjectB.Moments
