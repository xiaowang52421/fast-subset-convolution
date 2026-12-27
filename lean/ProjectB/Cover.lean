import ProjectB.Dense
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-! Counting bichromatic disagreement sets and selecting first witnesses.
    I indexes the differing positions in one class of ordered pairs. -/
namespace ProjectB.Cover
open Finset

section Separation
variable {I A E : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

abbrev Color (I A : Type*) := I → A → ZMod 2

def diff (x y : I → A) (c : Color I A) : I → ZMod 2 :=
  fun i => c i (x i) - c i (y i)

def hit (x y : I → A) (c : Color I A) : ℕ :=
  if diff x y c = 1 then 1 else 0

def lift (x : I → A) (v : I → ZMod 2) : Color I A :=
  fun i a => if a = x i then v i else 0

omit [Fintype A] [Fintype I] [DecidableEq I] in
lemma shift (x y : I → A) (h : ∀ i, x i ≠ y i) (c : Color I A) (v : I → ZMod 2) :
    diff x y (c + lift x v) = diff x y c + v := by
  funext i
  simp [diff, lift, (h i).symm]
  abel

/-- The denominator in the counting argument is 2^|I|, not 4^|I|. -/
theorem pair_count (x y : I → A) (h : ∀ i, x i ≠ y i) :
    (2 ^ Fintype.card I) * (∑ c : Color I A, hit x y c) = Fintype.card (Color I A) := by
  have trans (v : I → ZMod 2) :
      ∑ c : Color I A, hit x y (c + lift x v) = ∑ c : Color I A, hit x y c :=
    Equiv.sum_comp (Equiv.addRight (lift x v)) (hit x y)
  have single (c : Color I A) : ∑ v : I → ZMod 2, hit x y (c + lift x v) = 1 := by
    let z : I → ZMod 2 := 1 - diff x y c
    have good : diff x y c + z = 1 := by unfold z; abel
    rw [Fintype.sum_eq_single z]
    · simp [hit, shift x y h, good]
    · intro v hv
      have ne : diff x y c + v ≠ 1 := by
        intro ht
        exact hv (add_left_cancel (ht.trans good.symm))
      simp [hit, shift x y h, ne]
  calc
    _ = ∑ _ : I → ZMod 2, ∑ c : Color I A, hit x y c := by
      simp [ZMod.card]
    _ = ∑ v : I → ZMod 2, ∑ c : Color I A, hit x y (c + lift x v) := by
      simp_rw [trans]
    _ = _ := by rw [sum_comm]; simp [single]

theorem one_round (x y : E → I → A) (h : ∀ e i, x e i ≠ y e i) (s : Finset E) :
    ∃ c : Color I A, s.card ≤ 2^Fintype.card I * ∑ e ∈ s, hit (x e) (y e) c := by
  have same : ∑ _ : Color I A, s.card =
      ∑ c : Color I A, 2^Fintype.card I * ∑ e ∈ s, hit (x e) (y e) c := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [pair_count _ _ (h _)]
    simp [Nat.mul_comm]
  obtain ⟨c,_,hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty same.le
  exact ⟨c,hc⟩

end Separation

theorem incidence {I : Type*} (s : Finset I) (a : ℕ) :
    ∑ t ∈ s.powerset, 2^t.card * a = 3^s.card * a := by
  have h := Finset.sum_pow_mul_eq_add_pow (2:ℕ) 1 s
  simp only [one_pow, mul_one] at h
  rw [← Finset.sum_mul, h]

/-- A chosen first witness contributes the correction once on a covered edge. -/
theorem ownership {I A : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid A]
    (s : Finset I) (h : s.Nonempty) (a : A) :
    (∑ i : I, if i = s.min' h then a else 0) = a ∧ s.min' h ∈ s := by
  simp [Finset.min'_mem]

/-- If at least 1/B of the remaining pairs are removed every round,
    B rounds suffice to halve the list. This uses only natural numbers. -/
lemma halves (f : ℕ → ℕ) (B : ℕ) (hb : 0 < B)
    (mono : Antitone f) (step : ∀ i, f i ≤ B * (f i - f (i+1))) (a : ℕ) :
    2 * f (a+B) ≤ f a := by
  have aux : ∀ r, r ≤ B → r * f (a+B) ≤ B * (f a - f (a+r)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      have s := step (a+r)
      have h1 := mono (show a ≤ a+r by omega)
      have h2 := mono (show a+r ≤ a+r+1 by omega)
      have h3 := mono (show a+r ≤ a+B by omega)
      calc
        _ = r * f (a+B) + f (a+B) := by rw [Nat.succ_mul r]
        _ ≤ B * (f a - f (a+r)) + B * (f (a+r) - f (a+r+1)) :=
          Nat.add_le_add (ih (by omega)) (h3.trans s)
        _ = _ := by
          rw [← Nat.mul_add]
          apply congrArg (B * ·)
          change f a - f (a+r) + (f (a+r) - f (a+r+1)) = f a - f (a+r+1)
          omega
  have h := Nat.le_of_mul_le_mul_left (aux B le_rfl) hb
  have h' := mono (show a ≤ a+B by omega)
  omega

theorem exhausted (f : ℕ → ℕ) (B : ℕ) (hb : 0 < B)
    (mono : Antitone f) (step : ∀ i, f i ≤ B * (f i - f (i+1)))
    (w : ℕ) (size : f 0 < 2^w) : f (w*B) = 0 := by
  have work : ∀ i, 2^i * f (i*B) ≤ f 0 := by
    intro i
    induction i with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Nat.succ_mul r B, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (halves f B hb mono step _)).trans ih
  by_contra h
  have ge : 2^w ≤ 2^w * f (w*B) :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
  exact (not_le.mpr size) (ge.trans (work w))

section Schedule
variable {I A E : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- A schedule of at most w·2^d colorings for any one disagreement pattern. -/
theorem schedule (x y : E → I → A) (h : ∀ e i, x e i ≠ y e i)
    (s : Finset E) (w : ℕ) (size : s.card < 2^w) :
    ∃ c : ℕ → Color I A, ∀ e ∈ s, ∃ i < w * 2^Fintype.card I,
      diff (x e) (y e) (c i) = 1 := by
  classical
  let B := 2^Fintype.card I
  choose pick hp using (fun t => one_round x y h t)
  let live : ℕ → Finset E := Nat.rec s (fun _ t =>
    t.filter (fun e => diff (x e) (y e) (pick t) ≠ 1))
  have next (i : ℕ) : live (i+1) =
      (live i).filter (fun e => diff (x e) (y e) (pick (live i)) ≠ 1) := rfl
  let f := fun i => (live i).card
  have mono : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    unfold f
    rw [next]
    exact Finset.card_filter_le _ _
  have step (i : ℕ) : f i ≤ B * (f i - f (i+1)) := by
    have keep := hp (live i)
    simp only [hit, Finset.sum_boole, Nat.cast_id] at keep
    have total := Finset.card_filter_add_card_filter_not
      (s := live i) (fun e => diff (x e) (y e) (pick (live i)) = 1)
    apply keep.trans
    apply Nat.mul_le_mul_left
    unfold f
    rw [next]
    simp only [ne_eq]
    omega
  have empty : live (w * B) = ∅ := Finset.card_eq_zero.mp
    (exhausted f B (by unfold B; positivity) mono step w size)
  refine ⟨fun i => pick (live i), fun e he => ?_⟩
  by_contra! bad
  have remains : ∀ i, i ≤ w * B → e ∈ live i := by
    intro i
    induction i with
    | zero => exact fun _ => he
    | succ i ih =>
      intro bound
      rw [next]
      exact Finset.mem_filter.mpr ⟨ih (Nat.le_of_succ_le bound), bad i bound⟩
  have impossible := remains (w * B) le_rfl
  simp [empty] at impossible

end Schedule
end ProjectB.Cover
