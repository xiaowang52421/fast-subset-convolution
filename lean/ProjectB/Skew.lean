import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The Gaussian recurrence and the ordered expansion are adapted from
    the project's earlier BSV2/AppendixSkew.lean.  Here a primitive root
    is required only in the source domain. No unit test is imposed in
    the target ring, even if the order maps to zero. -/
namespace ProjectB.Clock
open Finset
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] {b n k : ℕ}

def gauss (r : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => r^(k+1) * gauss r n (k+1) + gauss r n k

theorem gauss_zero (r : R) (n : ℕ) : gauss r n 0 = 1 := by cases n <;> rfl

theorem gauss_high (r : R) (hk : n < k) : gauss r n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [gauss,ih (by omega : n < i+1),ih (by omega : n < i),mul_zero,zero_add]

theorem gauss_diagonal (r : R) (n : ℕ) : gauss r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gauss,gauss_high r (Nat.lt_succ_self _),mul_zero,zero_add,ih]

theorem gauss_difference (r : R) (n k : ℕ) :
    (1-r^(k+1))*gauss r (n+1) (k+1) = (1-r^(n+1))*gauss r n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [gauss_diagonal,gauss_diagonal]
    | succ k => rw [gauss_high _ (by omega : 1 < k+1+1),gauss_high _ (by omega : 0 < k+1),
                    mul_zero,mul_zero]
  | succ n ih =>
    have ha : (1-r^(n+1))*(r^k*gauss r n k) =
        (r^k-r^(n+1))*gauss r (n+1) k := by
      cases k with
      | zero => rw [pow_zero,one_mul,gauss_zero,gauss_zero]
      | succ k =>
        have hx := ih k
        rw [gauss] at hx ⊢
        linear_combination hx
    rw [gauss]
    calc
      _ = r*(r^k*((1-r^(k+1))*gauss r (n+1) (k+1))) +
          (1-r^(k+1))*gauss r (n+1) k := by rw [pow_succ' r k]; ring
      _ = r*((1-r^(n+1))*(r^k*gauss r n k)) +
          (1-r^(k+1))*gauss r (n+1) k := by rw [ih k,mul_left_comm (r^k)]
      _ = _ := by rw [ha,pow_succ' r (n+1),pow_succ' r k]; ring


theorem gauss_map {T : Type} [CommRing T] (φ : T →+* R) (q : T) (n k : ℕ) :
    gauss (φ q) n k = φ (gauss q n k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gauss]
  | succ i ih => cases k <;> simp [gauss,ih]

theorem gauss_specializes {T : Type} [CommRing T] [IsDomain T] (φ : T →+* R)
    {q : T} (hq : IsPrimitiveRoot q b) (hk : 0 < k) (hk' : k < b) :
    gauss (φ q) b k = 0 := by
  have hb : 1 ≤ b := by omega
  have h : (1-q^k)*gauss q b k = (1-q^b)*gauss q (b-1) (k-1) := by
    simpa only [Nat.sub_add_cancel hk,Nat.sub_add_cancel hb] using
      gauss_difference q (b-1) (k-1)
  rw [hq.pow_eq_one, sub_self, zero_mul] at h
  have hn : 1-q^k ≠ 0 := sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt hk.ne' hk').symm
  rw [gauss_map, (mul_eq_zero.mp h).resolve_left hn, map_zero]

variable {r : R} {X Y : A}

theorem skew_power (h : Y*X = r • (X*Y)) (k : ℕ) :
    Y^k * X = r^k • (X*Y^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' Y,mul_assoc,ih,mul_smul_comm,← mul_assoc,h,smul_mul_assoc,
        smul_smul,← pow_succ,mul_assoc]

def word (r : R) (X Y : A) (n k : ℕ) := gauss r n k • (X^(n-k)*Y^k)

theorem word_zero (r : R) (X Y : A) (n : ℕ) : word r X Y n 0 = X^n := by
  rw [word,gauss_zero,Nat.sub_zero,pow_zero,mul_one,one_smul]

theorem word_shift (h : Y*X = r • (X*Y)) (n k : ℕ) :
    word r X Y (n+1) (k+1) = word r X Y n (k+1)*X + word r X Y n k*Y := by
  rw [word,word,word,gauss,add_smul,Nat.add_sub_add_right]
  congr 1
  · by_cases hk : k+1 ≤ n
    · rw [smul_mul_assoc,mul_assoc,skew_power h,mul_smul_comm,smul_smul,
          mul_comm (gauss r n (k+1)),← mul_assoc,← pow_succ,
          show n-(k+1)+1=n-k by omega]
    · simp only [gauss_high r (Nat.lt_of_not_ge hk),mul_zero,zero_smul,zero_mul]
  · rw [smul_mul_assoc,mul_assoc,pow_succ Y]

theorem skew_expansion (h : Y*X = r • (X*Y)) (n : ℕ) :
    (X+Y)^n = ∑ k ∈ range (n+1), word r X Y n k := by
  induction n with
  | zero => rw [sum_range_one,word_zero,pow_zero,pow_zero]
  | succ n ih =>
    have htop : word r X Y n (n+1) = 0 := by
      rw [word,gauss_high r (Nat.lt_succ_self _),zero_smul]
    have hre : (∑ k ∈ range (n+1), word r X Y n (k+1)) + word r X Y n 0 =
        ∑ k ∈ range (n+1), word r X Y n k := by
      rw [← sum_range_succ',sum_range_succ _ (n+1),htop,add_zero]
    rw [pow_succ (X+Y),ih,sum_range_succ' _ (n+1)]
    simp only [word_shift h,sum_add_distrib,← sum_mul]
    rw [word_zero, pow_succ X,← word_zero r X Y n,mul_add,add_right_comm,← add_mul,hre]


theorem skew_sum_pow {T : Type} [CommRing T] [IsDomain T] (φ : T →+* R)
    {q : T} (hq : IsPrimitiveRoot q b) (hb : 0 < b)
    (h : Y*X = φ q • (X*Y)) : (X+Y)^b = X^b+Y^b := by
  rw [skew_expansion h,sum_range_succ,sum_eq_single_of_mem 0 (mem_range.mpr hb),word_zero]
  · rw [word,gauss_diagonal,one_smul,Nat.sub_self,pow_zero,one_mul]
  · intro k hk hne
    rw [word,gauss_specializes φ hq (Nat.pos_of_ne_zero hne) (mem_range.mp hk),zero_smul]

end ProjectB.Clock
