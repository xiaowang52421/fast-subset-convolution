import ProjectB.Moments
import ProjectB.Pascal
import Mathlib.Algebra.Module.BigOperators

/-! The global rank selector of Appendix B by a nonnegative-index
    factorization. No division is used in the additive data group. -/
namespace ProjectB.Combined
open Finset ProjectB.Moments

variable {ι A : Type*} [DecidableEq ι] [AddCommGroup A]

theorem interchange (f : Finset ι → A) (X : Finset ι) (h : ℕ) :
    zeta (step h f) X = step h (zeta f) X := by
  unfold step zeta
  have swap (Y : Finset ι) (hY : Y ∈ X.powerset) :
      (∑ t ∈ Y.powersetCard h, f (Y \ t)) =
      ∑ t ∈ X.powersetCard h, if t ⊆ Y then f (Y \ t) else 0 := by
    have filt : (X.powersetCard h).filter (fun t => t ⊆ Y) = Y.powersetCard h := by
      ext t
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun ht => ⟨ht.2, ht.1.2⟩,
        fun ht => ⟨⟨ht.1.trans (mem_powerset.mp hY), ht.2⟩, ht.1⟩⟩
    rw [← sum_filter, filt]
  rw [sum_congr rfl swap, sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_filter]
  refine sum_bij (fun Y _ => Y \ t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro Y hY
    exact mem_powerset.mpr <| sdiff_subset_sdiff_left t
      (mem_powerset.mp (mem_filter.mp hY).1)
  · intro Y hY Z hZ heq
    have hE := congrArg (fun V => t ∪ V) heq
    simpa only [union_sdiff_of_subset (mem_filter.mp hY).2,
      union_sdiff_of_subset (mem_filter.mp hZ).2] using hE
  · intro Z hZ
    have z := subset_sdiff.mp (mem_powerset.mp hZ)
    refine ⟨t ∪ Z, mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      (mem_powersetCard.mp ht).1 z.1), subset_union_left⟩, ?_⟩
    exact union_sdiff_cancel_left z.2.symm

def mix {b : ℕ} (a : ℕ) (v : Fin b → Finset ι → A) (h : Fin b) (Y : Finset ι) : A :=
  ∑ t : Fin b, Pascal.decode b a (#Y) h t • v t Y

def pack {b : ℕ} (a : ℕ) (v : Fin b → Finset ι → A) (X : Finset ι) : A :=
  ∑ h : Fin b, step h.val (mix a v h) X

theorem packed_row {b : ℕ} (a : ℕ) (v : Fin b → Finset ι → A)
    (X : Finset ι) (i : Fin b) (rank : #X = i.val+a) :
    zeta (pack a v) X = zeta (v i) X := by
  have split : zeta (pack a v) X =
      ∑ h : Fin b, zeta (step h.val (mix a v h)) X := by
    unfold zeta pack
    exact sum_comm
  rw [split]
  simp_rw [interchange, short_moments]
  rw [sum_comm]
  refine sum_congr rfl fun Y hY => ?_
  have hy : #Y ≤ i.val+a := rank ▸ card_le_card (mem_powerset.mp hY)
  simp_rw [mix, ← natCast_zsmul, Finset.smul_sum, ← mul_smul]
  rw [sum_comm, rank]
  simp_rw [← Finset.sum_smul, Pascal.selector b a (#Y) i _ hy]
  simp

end ProjectB.Combined
