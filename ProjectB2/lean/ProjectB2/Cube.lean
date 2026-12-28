import ProjectB2.Blocks

/-! Invertibility of the disjointness kernel on a cube with an optional fixed bit. -/

open Finset Matrix

namespace Astra

variable {ι K : Type*}

abbrev Word (ι : Type*) := ι → Bool

def Fixed (o : Option ι) (x : Word ι) : Prop := ∀ i, o = some i → x i = false

abbrev Face (o : Option ι) := {x : Word ι // Fixed o x}

variable [Fintype ι] [DecidableEq ι]
instance (o : Option ι) : DecidablePred (Fixed o) := fun _ => by
  unfold Fixed
  infer_instance

def faceEquiv (o : Option ι) : Face o ≃ ({i : ι // o ≠ some i} → Bool) where
  toFun x i := x.val i
  invFun y := ⟨fun i => if h : o = some i then false else y ⟨i,h⟩, by
    intro i h
    simp [h]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : o = some i
    · simp [h,x.property i h]
    · simp [h]
  right_inv y := by
    funext i
    simp [i.property]

theorem card_faces : (∑ o : Option ι, Fintype.card (Face o)) =
    2 ^ Fintype.card ι + Fintype.card ι * 2 ^ (Fintype.card ι - 1) := by
  have h (o : Option ι) : Fintype.card (Face o) =
      2 ^ Fintype.card {i : ι // o ≠ some i} := by
    rw [Fintype.card_congr (faceEquiv o), Fintype.card_fun, Fintype.card_bool]
  simp_rw [h, Fintype.card_subtype_compl (fun i : ι => _ = some i)]
  rw [Fintype.sum_option]
  simp

variable [Field K]

def disj (x y : Bool) : K := if x && y then 0 else 1

def undo (pin : Prop) [Decidable pin] (y z : Bool) : K :=
  if pin then (if y then 0 else 1)
  else if y && z then -1 else if y || z then 1 else 0

def disjMat (o : Option ι) : Matrix (Face o) (Face o) K :=
  Matrix.of fun x y => ∏ i, disj (K := K) (x.val i) (y.val i)

theorem disj_det (o : Option ι) : (disjMat (K := K) o).det ≠ 0 := by
  let B : Matrix (Face o) (Face o) K := Matrix.of fun y z =>
    ∏ i, undo (o = some i) (y.val i) (z.val i)
  refine Matrix.det_ne_zero_of_right_inverse (B := B) ?_
  ext x z
  let P : ι → Bool → K :=
    fun i b => disj (x.val i) b * undo (o = some i) b (z.val i)
  have hs (i : ι) : (∑ b, P i b) = if x.val i = z.val i then 1 else 0 := by
    by_cases h : o = some i
    · simp [P, disj, undo, h, x.property i h, z.property i h]
    · cases hx : x.val i <;> cases hz : z.val i <;>
        simp [P, disj, undo, h, hx, hz]
  have ht : (∑ y : {y : Word ι // ¬ Fixed o y}, ∏ i, P i (y.val i)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro y _
    obtain ⟨i,hi,hy⟩ := by simpa [Fixed, not_forall] using y.property
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [P, undo, hi, hy]
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [disjMat, B, of_apply, ← Finset.prod_mul_distrib]
  change (∑ y : Face o, ∏ i, P i (y.val i)) = _
  rw [← add_zero (∑ y : Face o, ∏ i, P i (y.val i)), ← ht,
    Fintype.sum_subtype_add_sum_subtype (Fixed o) (fun y => ∏ i, P i (y i)),
    ← Fintype.prod_sum P, ht]
  simp_rw [hs, Fintype.prod_boole, ← funext_iff, Subtype.val_inj]

end Astra
