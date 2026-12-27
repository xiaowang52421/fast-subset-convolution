import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith

/-! The deterministic multiscale cover. Scores, floors of thresholds, counts,
    a dyadic forest and the pigeonhole estimate all use integers. -/
namespace ProjectB.Bands
open Finset

lemma pair_sum (g : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ range n, (g (2*j) + g (2*j+1)) = ∑ j ∈ range (2*n), g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_succ, sum_range_succ,
                      add_assoc]

def excess (w : ℕ → ℕ) (x : ℕ → ℕ → ℤ) (t : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (w i), max (x i j - t i) 0

def hits (w : ℕ → ℕ) (x : ℕ → ℕ → ℤ) (t : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((range (w i)).filter fun j => t i < x i j).card

variable (w : ℕ → ℕ) (x : ℕ → ℕ → ℤ) (t : ℕ → ℤ)

theorem step (i : ℕ) (hw : w i = 2 * w (i+1))
    (hx : ∀ j < w (i+1), x (i+1) j = x i (2*j) + x i (2*j+1))
    (ht : 0 ≤ t (i+1)) :
    excess w x t (i+1) - excess w x t i ≤ 2 * t i * hits w x t (i+1) := by
  rw [sub_le_iff_le_add']
  unfold excess hits
  rw [hw, ← pair_sum]
  rw [show 2*t i * (↑((range (w (i+1))).filter fun j => t (i+1)<x (i+1) j).card : ℤ)
      = ∑ _j ∈ (range (w (i+1))).filter (fun j => t (i+1)<x (i+1) j), 2*t i by
      rw [sum_const, nsmul_eq_mul, mul_comm]]
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  specialize hx j (mem_range.mp hj)
  split_ifs <;> omega

theorem telescope (h : ℕ)
    (hw : ∀ i < h, w i = 2 * w (i+1))
    (hx : ∀ i < h, ∀ j < w (i+1), x (i+1) j = x i (2*j) + x i (2*j+1))
    (ht : ∀ i < h, 0 ≤ t (i+1))
    (leaves : ∀ j < w 0, x 0 j ≤ t 0) :
    ∑ j ∈ range (w h), x h j ≤
      (w h : ℤ)*t h + ∑ i ∈ range h, 2*t i*hits w x t (i+1) := by
  have e0 : excess w x t 0 = 0 := by
    apply sum_eq_zero
    intro j hj
    exact max_eq_right (sub_nonpos.mpr (leaves j (mem_range.mp hj)))
  have bound := sum_le_sum (s := range h) fun i hi => step w x t i
    (hw i (mem_range.mp hi)) (hx i (mem_range.mp hi)) (ht i (mem_range.mp hi))
  rw [sum_range_sub, e0, sub_zero] at bound
  apply le_trans _ (add_le_add_right bound _)
  unfold excess
  rw [show (w h : ℤ)*t h = ∑ _ ∈ range (w h), t h by simp, ← sum_add_distrib]
  exact sum_le_sum fun j _ => by omega

theorem find_scale (h : ℕ) (B L : ℤ)
    (hw : ∀ i < h, w i = 2 * w (i+1))
    (hx : ∀ i < h, ∀ j < w (i+1), x (i+1) j = x i (2*j) + x i (2*j+1))
    (ht : ∀ i < h, 0 ≤ t (i+1))
    (leaves : ∀ j < w 0, x 0 j ≤ t 0)
    (mass : B ≤ ∑ j ∈ range (w h), x h j)
    (thin : 4*(w h : ℤ)*t h ≤ B)
    (hp : 0 < B) (hl : 0 < L) (levels : h ≤ L) :
    ∃ i < h, B ≤ 8*L*t i*hits w x t (i+1) := by
  have charge := mass.trans (telescope w x t h hw hx ht leaves)
  have need : 2*B ≤ 4*(∑ i ∈ range h, 2*t i*hits w x t (i+1)) := by
    linarith
  by_contra! miss
  have upper : 4*L*(∑ i ∈ range h, 2*t i*hits w x t (i+1)) ≤ (h : ℤ)*B := by
    rw [mul_sum, show (h : ℤ)*B = ∑ _ ∈ range h, B by simp]
    refine sum_le_sum fun i hi => ?_
    linarith [miss i (mem_range.mp hi)]
  have a := mul_le_mul_of_nonneg_left need hl.le
  have b := mul_le_mul_of_nonneg_right levels hp.le
  linarith [mul_pos hl hp]

end ProjectB.Bands
