import ProjectB2.Specialize

/-!
A complete lower bound on decompositions of the disjoint triples tensor.
The result concerns one bitwise-separated side. It makes no claim for a
general trilinear decomposition with all three sides unrestricted.
-/

open Finset Matrix
noncomputable section
namespace Astra

variable {ι K G : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype G]

section
variable [DecidableEq K] [DecidableEq G]

def table (c : Bits ι G K) (A : Side ι G K) : Option ι → Side ι G K
  | none => A
  | some i => extra c i A

theorem Tests.lower {A B : Side ι G K} {c : Bits ι G K}
    (h : Tests A B c) :
    2 ^ Fintype.card ι + Fintype.card ι * 2 ^ (Fintype.card ι - 1) ≤
      Fintype.card G := by
  let U : Matrix (Sigma (@Face ι)) G (Poly ι K) := Matrix.of fun x g =>
    table c A x.fst x.snd.val g
  let V : Matrix G (Sigma (@Face ι)) (Poly ι K) := Matrix.of fun g y =>
    table c B y.fst y.snd.val g * weight c test g
  let D := fun o => blockOf c (table c A o) (table c B o) o
  have huv (i j : Option ι) (x : Face i) (y : Face j) :
      (U * V) ⟨i,x⟩ ⟨j,y⟩ =
      pair c test (table c A i x.val) (table c B j y.val) := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [← card_faces]
  refine lower_of_blocks U V D (fun i a b => huv i i a b) ?_ ?_
  · intro i j hij x y
    rw [huv]
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j =>
        rw [pair_swap]
        exact h.symm.cancel j y.val x.val (y.property j rfl) test rfl
    | some i =>
      cases j with
      | none => exact h.cancel i x.val y.val (x.property i rfl) test rfl
      | some j =>
        exact h.cross i j (fun hh => hij (congrArg some hh)) x.val y.val (x.property i rfl)
  · intro i
    cases i with
    | none => exact h.basic_det
    | some i => exact h.extra_det i

end

/-- Over every field, with arbitrary finite bit and gate sets, the number
of gates of a representation with one separated side is at least N+nN/2.
The displayed natural-number expression works also for n=0. -/
theorem one_separated_side {A B : Word ι → G → K} {c : Bits ι G K}
    (h : Represents A B c) :
    2 ^ Fintype.card ι + Fintype.card ι * 2 ^ (Fintype.card ι - 1) ≤
      Fintype.card G := by
  classical
  exact h.tests.lower

end Astra
