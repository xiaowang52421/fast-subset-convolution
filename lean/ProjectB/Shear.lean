import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The two group commutators of Section 4 as identities in an algebra.
    This step does not use a field or a division operation. -/
namespace ProjectB.Shear
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

theorem first (P Q S T : A) (hP : (1+P)*(1+S)=1) (hQ : (1+Q)*(1+T)=1)
    (pq : P*Q=0) (st : S*T=0) (pt : P*T=0) :
    (1+P)*(1+Q)*(1+S)*(1+T) = 1+Q*S := by
  have pair (X Y : A) (h : X*Y=0) : (1+X)*(1+Y)=1+X+Y := by
    rw [mul_add, mul_one, add_mul, one_mul, h, add_zero]
  rw [mul_assoc ((1+P)*(1+Q)), pair P Q pq, pair S T st]
  have h : (1+P)*T = T := by rw [add_mul, one_mul, pt, add_zero]
  rw [add_mul, mul_add, hP, h, mul_add, mul_add, mul_one]
  rw [mul_add, mul_one, add_mul, one_mul] at hQ
  calc
    _ = (1+Q+(T+Q*T))+Q*S := by abel
    _ = 1+Q*S := by rw [hQ]

theorem inverse_pair (P : A) (idp : P * P = P) (x y : R) (h : x+y+x*y=0) :
    (1+x • P)*(1+y • P) = 1 := by
  rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, idp,
    smul_smul, ← add_assoc, add_assoc (1 : A), ← add_smul, add_assoc (1 : A),
    ← add_smul, h, zero_smul, add_zero]

theorem idempotent (P Q : A) (pp : P*P=P) (qq : Q*Q=Q) (pq : P*Q=0)
    (x y : R) (h : x+y+x*y=0) :
    (1+x • P)*(1+x • Q)*(1+y • P)*(1+y • Q) = 1+(x*y) • (Q*P) := by
  have zero (a b : R) : (a • P)*(b • Q) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, pq, smul_zero, smul_zero]
  rw [first _ _ _ _ (inverse_pair P pp x y h) (inverse_pair Q qq x y h)
    (zero x x) (zero y y) (zero x y), smul_mul_assoc, mul_smul_comm, smul_smul]

theorem second (P S U : A) (h : (1+P)*(1+S)=1) (un : U*U=0) (us : U*S=0) :
    (1+P)*(1+U)*(1+S)*(1-U) = 1+P*U := by
  have aux : (1+U)*(1+S)=1+S+U := by
    rw [add_mul, one_mul, mul_add, mul_one, us, add_zero]
  have s : (1+(1+P)*U)*U = U := by
    rw [add_mul (1 : A), one_mul, mul_assoc, un, mul_zero, add_zero]
  rw [mul_assoc (1+P), aux, mul_add, h, mul_sub, mul_one, s, add_mul, one_mul]
  abel

theorem parameter (a b : R) (h : a*b=1) : (a-1)+(b-1)+(a-1)*(b-1)=0 := by
  calc
    _ = a*b-1 := by ring
    _ = 0 := by rw [h, sub_self]

/-- For the two distinct coordinate projectors P and J the second
    commutator multiplies the indicated row of QP by x²y. -/
theorem isolate (P Q J : A) (pp : P*P=P) (qq : Q*Q=Q) (jj : J*J=J)
    (pq : P*Q=0) (pj : P*J=0) (x y : R) (h : x+y+x*y=0) :
    let C := (1+x • P)*(1+x • Q)*(1+y • P)*(1+y • Q)
    (1+x • J)*C*(1+y • J)*(1-(x*y) • (Q*P)) = 1+(x*(x*y)) • (J*(Q*P)) := by
  dsimp only
  have nil : ((x*y) • (Q*P))*((x*y) • (Q*P)) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, mul_assoc Q P, pq,
      mul_zero, zero_mul, smul_zero, smul_zero]
  have z : ((x*y) • (Q*P))*(y • J)=0 := by
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc, pj, mul_zero, smul_zero, smul_zero]
  rw [idempotent P Q pp qq pq x y h, second _ _ _ (inverse_pair J jj x y h) nil z,
    smul_mul_assoc, mul_smul_comm, smul_smul]

end ProjectB.Shear
