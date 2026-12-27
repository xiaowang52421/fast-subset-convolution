import ProjectB.Pascal

/-! The translated zeta minor for a lower ideal, in particular a Hamming ball.
    The index list is any linear extension of inclusion on the ideal. -/
namespace ProjectB.Ball
open Matrix Finset

variable {ι I : Type*} [DecidableEq ι]

def slope (c : Finset ι) (i : ι) : ℤ := if i ∈ c then 1 else -1
def offset (c : Finset ι) (i : ι) : ℤ := if i ∈ c then 0 else 1
def bit (x : Finset ι) (i : ι) : ℤ := if i ∈ x then 1 else 0

def coeff (z t c : Finset ι) : ℤ :=
  (∏ i ∈ t, slope c i) * ∏ i ∈ z \ t, offset c i

/-- The translated column x xor c avoids z iff the bits of x and c agree on z. -/
def avoid (z x c : Finset ι) : ℤ :=
  ∏ i ∈ z, if (i ∈ x ↔ i ∈ c) then 1 else 0

theorem expand (z x c : Finset ι) :
    avoid z x c =
    ∑ t ∈ z.powerset, coeff z t c * (if t ⊆ x then (1:ℤ) else 0) := by
  have singleBit (i : ι) : (if (i ∈ x ↔ i ∈ c) then (1:ℤ) else 0) =
      slope c i * bit x i + offset c i := by
    by_cases hc : i ∈ c <;> by_cases hx : i ∈ x <;> simp [slope, bit, offset, hc, hx]
  unfold avoid
  simp_rw [singleBit]
  rw [Finset.prod_add (fun i => slope c i * bit x i) (offset c)]
  refine sum_congr rfl fun t _ => ?_
  have test : (∏ i ∈ t, bit x i) = if t ⊆ x then 1 else 0 := by
    unfold bit
    rw [Finset.prod_boole]
    simp only [Finset.subset_iff]
  rw [prod_mul_distrib, test, coeff, mul_right_comm]

def lower (L : I → Finset ι) (c : Finset ι) : Matrix I I ℤ :=
  fun i j => if L j ⊆ L i then coeff (L i) (L j) c else 0

def upper (L : I → Finset ι) : Matrix I I ℤ :=
  fun i j => if L i ⊆ L j then 1 else 0

def minor (L : I → Finset ι) (c : Finset ι) : Matrix I I ℤ :=
  fun i j => avoid (L i) (L j) c

variable [Fintype I] [LinearOrder I] (L : I → Finset ι)
  (order : ∀ i j, L i ⊆ L j → i ≤ j)
  (closed : ∀ i t, t ⊆ L i → ∃ j, L j = t)

include order closed in
theorem factor (c : Finset ι) : minor L c = lower L c * upper L := by
  ext i j
  rw [Matrix.mul_apply]
  unfold minor lower upper
  simp only [expand, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine sum_bij (fun k _ => L k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    exact mem_powerset.mpr (mem_filter.mp hk).2
  · intro k _ l _ h
    exact le_antisymm (order _ _ (le_of_eq h)) (order _ _ (le_of_eq h.symm))
  · intro t ht
    obtain ⟨k,hk⟩ := closed i t (mem_powerset.mp ht)
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk ▸ mem_powerset.mp ht⟩, hk⟩

include order closed in
theorem signed_minor (c : Finset ι) :
    (minor L c).det = (-1 : ℤ) ^ (∑ i : I, (L i \ c).card) := by
  have hL : (lower L c).IsLowerTriangular := by
    intro i j hij
    exact ite_eq_right fun h => not_le.mpr (show i < j from hij) (order j i h)
  have hU : (upper L).IsUpperTriangular := by
    intro i j hij
    exact ite_eq_right fun h => not_le.mpr (show j < i from hij) (order i j h)
  rw [factor L order closed, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL,
      Matrix.det_of_isUpperTriangular hU]
  simp [upper, lower, coeff]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (L i \ c) = (L i).filter (fun j => j ∉ c) := by
    ext j
    simp
  rw [h, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ c <;> simp [slope, hj]

include order closed in
theorem translated_minor (c : Finset ι) :
    (minor L c).det = 1 ∨ (minor L c).det = -1 := by
  rw [signed_minor L order closed, ← mul_self_eq_one_iff, ← mul_pow]
  simp

end ProjectB.Ball
