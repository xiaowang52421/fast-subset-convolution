import ProjectB2.Cube

/-! Exact contraction of an inserted bit, including the transposed orientation.
The coefficients are arbitrary in a commutative ring.  The integer version
specializes to central coefficients in any unital associative ring. -/

open Finset

namespace Astra.Insert

variable {ι R : Type*}

abbrev Rest (i : ι) := {j : ι // j ≠ i}

def drop (i : ι) (x : Word ι) : Word (Rest i) := fun j => x j.val

variable [DecidableEq ι]

def place (i : ι) (a : Bool) (x : Word (Rest i)) : Word ι :=
  fun j => if h : j = i then a else x ⟨j,h⟩

@[simp] theorem at_place (i : ι) (a : Bool) (x : Word (Rest i)) :
    place i a x i = a := by simp [place]

@[simp] theorem drop_place (i : ι) (a : Bool) (x : Word (Rest i)) :
    drop i (place i a x) = x := by
  funext j
  simp [drop,place,j.property]

theorem place_drop (i : ι) (x : Word ι) : place i (x i) (drop i x) = x := by
  funext j
  by_cases h : j = i <;> simp [place,drop,h]

def peel (i : ι) : Word ι ≃ Bool × Word (Rest i) where
  toFun x := (x i, drop i x)
  invFun y := place i y.1 y.2
  left_inv := place_drop i
  right_inv y := by simp

variable [Fintype ι]

def weight (x : Word ι) : ℕ := (univ.filter fun j => x j = true).card

omit [DecidableEq ι] in
theorem contributors (x : Word ι) (r : ℕ) (h : r ≤ weight x) :
    (univ.filter fun j => x j = false).card ≤ Fintype.card ι - r := by
  have c := card_filter_add_card_filter_not (s := univ) (fun j => x j = true)
  simp only [Bool.not_eq_true,card_univ] at c
  unfold weight at h
  omega

theorem weight_zero (i : ι) (x : Word (Rest i)) :
    weight (place i false x) = weight x := by
  unfold weight
  apply card_bij' (fun j hj => ⟨j, by
      intro h
      subst j
      simp at hj⟩) (fun j _ => j.val)
  · intros
    rfl
  · intros
    rfl
  · intro j hj
    have h : j ≠ i := by
      intro e
      subst j
      simp at hj
    simpa [place,h] using hj
  · intro j hj
    simpa [place,j.property] using hj

variable [CommRing R]

def zbit (upper x y : Bool) : R :=
  if upper then (if x && !y then 0 else 1) else (if y && !x then 0 else 1)

def extra (upper y : Bool) : R := if y then (if upper then 0 else -1) else 1

def kernel (upper : Bool) (x y : Word ι) : R := ∏ j, zbit upper (x j) (y j)

def zeta (upper : Bool) (f : Word ι → R) (x : Word ι) : R :=
  ∑ y, kernel upper x y * f y

def extend (upper : Bool) (i : ι) (f : Word (Rest i) → R) (y : Word ι) : R :=
  extra upper (y i) * f (drop i y)

theorem kernel_factor (upper : Bool) (i : ι) (x y : Word ι) :
    (kernel upper x y : R) = zbit upper (x i) (y i) *
       kernel upper (drop i x) (drop i y) := by
  let f : ι → R := fun j => zbit upper (x j) (y j)
  have h := prod_subtype (p := fun j => j = i) (F := Subtype.fintype fun j => j = i) {i} (by simp) f
  rw [prod_singleton] at h
  exact (Fintype.prod_subtype_mul_prod_subtype (fun j => j = i) f).symm.trans
    (congrArg (fun a => a * kernel upper (drop i x) (drop i y)) h.symm)

theorem insertion (upper : Bool) (i : ι) (f : Word (Rest i) → R) (x : Word ι) :
    zeta upper (extend upper i f) x =
      if x i = false then zeta upper f (drop i x) else 0 := by
  unfold zeta
  rw [← (peel i).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [show ∀ y, (peel i).symm y = place i y.1 y.2 from fun _ => rfl,
    extend, kernel_factor upper i, at_place, drop_place]
  cases upper <;> cases hx : x i <;> simp [zbit,extra]

theorem encoded_row (upper : Bool) (f : (i : ι) → Word (Rest i) → R)
    (a : ι → R) (x : Word ι) :
    zeta upper (fun y => ∑ i, a i * extend upper i (f i) y) x =
      ∑ i ∈ univ.filter (fun j => x j = false), a i * zeta upper (f i) (drop i x) := by
  rw [sum_filter]
  change (∑ y, kernel upper x y * ∑ i, a i * extend upper i (f i) y) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← show a i * zeta upper (extend upper i (f i)) x =
      ∑ y, kernel upper x y * (a i * extend upper i (f i) y) from by
        unfold zeta
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        rw [mul_left_comm]]
  rw [insertion, mul_ite, mul_zero]

theorem unique_place (i : ι) (y : Word (Rest i)) :
    ∃! x : Word ι, x i = false ∧ drop i x = y ∧ weight x = weight y := by
  refine ⟨place i false y, ⟨at_place .., drop_place .., weight_zero ..⟩, ?_⟩
  intro x hx
  exact (place_drop i x).symm.trans (by rw [hx.1,hx.2.1])

end Astra.Insert
