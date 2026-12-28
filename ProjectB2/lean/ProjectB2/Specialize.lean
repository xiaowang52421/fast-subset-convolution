import ProjectB2.Clear

/-! Different blocks use different specializations to certify nonvanishing. -/

open Finset MvPolynomial Matrix
noncomputable section
namespace Astra

variable {ι K G : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype G]

def blockOf (c : Bits ι G K) (A B : Side ι G K) (o : Option ι) :
    Matrix (Face o) (Face o) (Poly ι K) :=
  Matrix.of fun x y => pair c test (A x.val) (B y.val)

omit [Fintype ι] [DecidableEq ι] in
theorem det_of_eval {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J (Poly ι K)) (p : ι → K)
    (h : ((eval p).mapMatrix M).det ≠ 0) : M.det ≠ 0 := by
  rw [← RingHom.map_det] at h
  exact fun hz => h (hz ▸ map_zero (eval p))

theorem Tests.basic_det {A B : Side ι G K} {c : Bits ι G K}
    (h : Tests A B c) : (blockOf c A B none).det ≠ 0 := by
  apply det_of_eval _ (fun _ => 1)
  have hh : (eval (fun _ => (1 : K))).mapMatrix (blockOf c A B none) =
      disjMat (K := K) none := by
    ext x y
    rw [RingHom.mapMatrix_apply, map_apply]
    rw [blockOf, of_apply, h x.val y.val test, map_prod, disjMat, of_apply]
    refine prod_congr rfl fun i _ => ?_
    cases x.val i <;> cases y.val i <;> simp [test,moment,disj]
  rw [hh]
  exact disj_det none

variable [DecidableEq K] [DecidableEq G]

def point (i : ι) (j : ι) : K := if j = i then 0 else 1

omit [Fintype ι] [DecidableEq G] in
theorem delta_ne (c : Bits ι G K) (i : ι) :
    eval (point i) (delta c i) ≠ 0 := by
  rw [delta, map_prod]
  refine prod_ne_zero_iff.mpr fun g _ => ?_
  by_cases hg : c g i true = 0 <;> simp [factor,hg,point]

theorem eval_rho (c : Bits ι G K) (i : ι) (g : G) :
    eval (point i) (rho c i g ^ 2 * weight c test g) =
    eval (point i) (delta c i) ^ 2 * eval (point i) (weight c test g) := by
  rw [map_mul, map_pow]
  by_cases hg : c g i true = 0
  · have hw : eval (point i) (weight c test g) = 0 := by
      rw [weight, map_prod]
      apply prod_eq_zero (mem_univ i)
      simp [test,point,hg]
    simp [hw]
  · have he : eval (point i) (rho c i g) = eval (point i) (delta c i) := by
      rw [delta, ← mul_prod_erase _ (factor c i) (mem_univ g), rho, map_mul, map_mul]
      simp [factor, hg, point]
    rw [he]

def inner (c : Bits ι G K) (A B : Side ι G K) (i : ι) :
    Matrix (Face (some i)) (Face (some i)) (Poly ι K) :=
  Matrix.of fun x y => ∑ g, A x.val g * B y.val g * rho c i g ^ 2 * weight c test g

theorem Tests.inner_eval {A B : Side ι G K} {c : Bits ι G K}
    (h : Tests A B c) (i : ι) :
    (eval (point i)).mapMatrix (inner c A B i) =
    (eval (point i) (delta c i) ^ 2) • disjMat (K := K) (some i) := by
  ext x y
  rw [RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul]
  have hb : eval (point i) (pair c test (A x.val) (B y.val)) =
      disjMat (K := K) (some i) x y := by
    rw [h, map_prod, disjMat, of_apply]
    refine prod_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst j
      simp [x.property i rfl, y.property i rfl, moment, test, disj]
    · cases x.val j <;> cases y.val j <;> simp [test,moment,point,disj,hji]
  rw [← hb, inner, of_apply, map_sum, pair, map_sum, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_assoc (A x.val g * B y.val g), map_mul, eval_rho, map_mul _
    (A x.val g * B y.val g)]
  ring

theorem Tests.extra_det {A B : Side ι G K} {c : Bits ι G K}
    (h : Tests A B c) (i : ι) :
    (blockOf c (extra c i A) (extra c i B) (some i)).det ≠ 0 := by
  have hind : (inner c A B i).det ≠ 0 := by
    apply det_of_eval _ (point i)
    rw [h.inner_eval, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (delta_ne _ _))) (disj_det _)
  have he : blockOf c (extra c i A) (extra c i B) (some i) =
      (X i ^ 2 : Poly ι K) • inner c A B i := by
    apply Matrix.ext
    intro x y
    rw [Matrix.smul_apply, smul_eq_mul]
    exact h.same i x.val y.val (x.property i rfl)
  rw [he, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (X_ne_zero _))) hind

end Astra
