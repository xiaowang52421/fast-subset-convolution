import ProjectB2.Moments
import Mathlib.Tactic.LinearCombination

/-!
A denominator-free version of the extra rows. A gate with zero upper
coordinate never has to be excluded or assigned an inverse.
-/

open Finset MvPolynomial
noncomputable section
namespace Astra

variable {ι K G : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
  [Fintype G] [DecidableEq G]

def factor (c : Bits ι G K) (i : ι) (g : G) : Poly ι K :=
  if c g i true = 0 then 1 else C (c g i false) * X i + C (c g i true)

def delta (c : Bits ι G K) (i : ι) : Poly ι K := ∏ g, factor c i g

def rho (c : Bits ι G K) (i : ι) (g : G) : Poly ι K :=
  C (c g i true) * ∏ h ∈ univ.erase g, factor c i h

theorem rho_mul_weight (c : Bits ι G K) (i : ι) (g : G) (u : Test ι K)
    (hu : u i = test i) :
    rho c i g * weight c u g = delta c i * weight c (pick u i) g := by
  let w := fun v : Test ι K => fun j : ι =>
    C (c g j false) * v j false + C (c g j true) * v j true
  have hw : (∏ j ∈ univ.erase i, w (pick u i) j) = ∏ j ∈ univ.erase i, w u j := by
    refine prod_congr rfl fun j hj => ?_
    simp [w, pick, Function.update_of_ne (mem_erase.mp hj).1]
  change rho c i g * (∏ j, w u j) = delta c i * ∏ j, w (pick u i) j
  rw [← mul_prod_erase _ (w u) (mem_univ i),
    ← mul_prod_erase _ (w (pick u i)) (mem_univ i), hw]
  have h1 : w (pick u i) i = C (c g i true) := by simp [w,pick]
  have h2 : w u i = C (c g i false) * X i + C (c g i true) := by simp [w,hu,test]
  rw [h1,h2]
  unfold delta rho
  rw [← mul_prod_erase _ (factor c i) (mem_univ g)]
  by_cases h : c g i true = 0
  · simp [h]
  · rw [show factor c i g = C (c g i false) * X i + C (c g i true) by simp [factor,h]]
    ring

def extra (c : Bits ι G K) (i : ι) (A : Side ι G K) (x : Word ι) : Row ι G K :=
  fun g => X i * rho c i g * A x g - delta c i * A (up x i) g

theorem pair_extra_left (c : Bits ι G K) (i : ι) (A : Side ι G K)
    (x : Word ι) (b : Row ι G K) (u : Test ι K) (hu : u i = test i) :
    pair c u (extra c i A x) b =
    delta c i * (X i * pair c (pick u i) (A x) b - pair c u (A (up x i)) b) := by
  simp only [pair, extra, mul_sub, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  linear_combination X i * A x g * b g * rho_mul_weight c i g u hu

omit [DecidableEq K] [DecidableEq ι] [DecidableEq G] in
theorem pair_swap (c : Bits ι G K) (u : Test ι K) (a b : Row ι G K) :
    pair c u a b = pair c u b a :=
  sum_congr rfl fun g _ => by rw [mul_comm (a g)]

theorem Tests.cancel {A B : Side ι G K} {c : Bits ι G K}
    (h : Tests A B c) (i : ι) (x y : Word ι) (hx : x i = false)
    (u : Test ι K) (hu : u i = test i) :
    pair c u (extra c i A x) (B y) = 0 := by
  rw [pair_extra_left _ _ _ _ _ _ hu, h.shift u i hu x y hx, sub_self, mul_zero]

theorem Tests.cross {A B : Side ι G K} {c : Bits ι G K}
    (h : Tests A B c) (i j : ι) (hne : i ≠ j) (x y : Word ι) (hx : x i = false) :
    pair c test (extra c i A x) (extra c j B y) = 0 := by
  have hu : pick (test (K := K)) j i = test i := Function.update_of_ne hne _ _
  rw [pair_swap, pair_extra_left _ _ _ _ _ _ rfl,
    pair_swap c (pick test j), pair_swap c test,
    h.cancel _ _ _ hx _ hu, h.cancel _ _ _ hx _ rfl]
  simp

theorem Tests.same {A B : Side ι G K} {c : Bits ι G K}
    (h : Tests A B c) (i : ι) (x y : Word ι) (hx : x i = false) :
    pair c test (extra c i A x) (extra c i B y) =
    X i ^ 2 * ∑ g, A x g * B y g * rho c i g ^ 2 * weight c test g := by
  have h1 := h.cancel i x (up y i) hx test rfl
  have h2 := h.zero test i x y
  have heq : pair c test (extra c i A x) (extra c i B y) =
      X i ^ 2 * (∑ g, A x g * B y g * rho c i g ^ 2 * weight c test g) -
      delta c i * pair c test (extra c i A x) (B (up y i)) -
      X i * delta c i ^ 2 * pair c (pick test i) (A (up x i)) (B y) := by
    simp only [pair, extra, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun g _ => ?_
    linear_combination -X i * delta c i * A (up x i) g * B y g *
      rho_mul_weight c i g test rfl
  rw [heq, h1, h2]
  ring

end Astra
