import ProjectB2.Cube

/-!
The tensor identity implies all product tests. No specialization at an
inverse of a scalar in the input field is needed.
-/

open Finset MvPolynomial

noncomputable section
namespace Astra

variable {ι K G : Type*} [Field K]

def triple (x y z : Bool) : K :=
  if x then (if y || z then 0 else 1)
  else if y == z then 0 else 1

abbrev Poly (ι K : Type*) [Field K] := MvPolynomial ι K
abbrev Test (ι K : Type*) [Field K] := ι → Bool → Poly ι K
abbrev Row (ι G K : Type*) [Field K] := G → Poly ι K
abbrev Side (ι G K : Type*) [Field K] := Word ι → Row ι G K
abbrev Bits (ι G K : Type*) := G → ι → Bool → K

variable [Fintype ι] [Fintype G]

/-- Two arbitrary sides and one side separated by bits. -/
def Represents (A B : Word ι → G → K) (c : Bits ι G K) : Prop :=
  ∀ x y z : Word ι, (∑ g, A x g * B y g * ∏ i, c g i (z i)) =
    ∏ i, triple (K := K) (x i) (y i) (z i)

def moment (u : Bool → Poly ι K) (x y : Bool) : Poly ι K :=
  if x then (if y then 0 else u false)
  else if y then u false else u true

def weight (c : Bits ι G K) (u : Test ι K) (g : G) : Poly ι K :=
  ∏ i, (C (c g i false) * u i false + C (c g i true) * u i true)

def pair (c : Bits ι G K) (u : Test ι K) (a b : Row ι G K) : Poly ι K :=
  ∑ g, a g * b g * weight c u g

def Tests (A B : Side ι G K) (c : Bits ι G K) : Prop :=
  ∀ x y u, pair c u (A x) (B y) = ∏ i, moment (u i) (x i) (y i)

def liftSide (A : Word ι → G → K) : Side ι G K := fun x g => C (A x g)

theorem Tests.symm {A B : Side ι G K} {c : Bits ι G K} (h : Tests A B c) :
    Tests B A c := by
  intro x y u
  have sw : pair c u (B x) (A y) = pair c u (A y) (B x) := by
    unfold pair
    exact sum_congr rfl fun g _ => by rw [mul_comm (B x g)]
  rw [sw, h]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> rfl

variable [DecidableEq ι]

theorem Represents.tests {A B : Word ι → G → K} {c : Bits ι G K}
    (h : Represents A B c) : Tests (liftSide A) (liftSide B) c := by
  intro x y u
  have hw (g : G) : weight c u g =
      ∑ z : Word ι, C (∏ i, c g i (z i)) * ∏ i, u i (z i) := by
    simp_rw [map_prod, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => C (c g i b) * u i b)]
    unfold weight
    exact prod_congr rfl fun i _ => by simp [add_comm]
  have hw' (g : G) (z : Word ι) :
      liftSide A x g * liftSide B y g * (C (∏ i, c g i (z i)) * ∏ i, u i (z i)) =
        C (A x g * B y g * ∏ i, c g i (z i)) * ∏ i, u i (z i) := by
    simp [liftSide, mul_assoc]
  have hsum (z : Word ι) :
      (∑ g, C (A x g * B y g * ∏ i, c g i (z i)) * ∏ i, u i (z i)) =
      ∏ i, C (triple (K := K) (x i) (y i) (z i)) * u i (z i) := by
    rw [← sum_mul, ← map_sum, h x y z, map_prod, prod_mul_distrib]
  unfold pair
  simp_rw [hw, mul_sum, hw']
  rw [sum_comm]
  simp_rw [hsum]
  rw [← Fintype.prod_sum (fun i b => C (triple (K := K) (x i) (y i) b) * u i b)]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp [moment, triple]

def test : Test ι K := fun i b => if b then 1 else X i

def pick (u : Test ι K) (i : ι) : Test ι K :=
  Function.update u i (fun b => if b then 1 else 0)

def up (x : Word ι) (i : ι) : Word ι := Function.update x i true

theorem Tests.shift {A B : Side ι G K} {c : Bits ι G K}
    (h : Tests A B c) (u : Test ι K) (i : ι) (hu : u i = test i)
    (x y : Word ι) (hx : x i = false) :
    X i * pair c (pick u i) (A x) (B y) = pair c u (A (up x i)) (B y) := by
  rw [h, h, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun j => moment (u j) (up x i j) (y j)) (mem_univ i), ← mul_assoc]
  congr 1
  · cases y i <;> simp [pick, up, hu, test, hx, moment]
  · refine prod_congr rfl fun j hj => ?_
    have hji := (mem_erase.mp hj).1
    simp only [pick, up, Function.update_of_ne hji]

theorem Tests.zero {A B : Side ι G K} {c : Bits ι G K}
    (h : Tests A B c) (u : Test ι K) (i : ι) (x y : Word ι) :
    pair c (pick u i) (A (up x i)) (B y) = 0 := by
  rw [h]
  apply prod_eq_zero (mem_univ i)
  cases y i <;> simp [pick, up, moment]

end Astra
