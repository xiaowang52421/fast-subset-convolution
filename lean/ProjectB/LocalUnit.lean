import ProjectB.Certificate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Prime.Factorial

/-! Unit differences in the prime fibers and recombination modulo a factorial.
   All quotient maps in this file are made before the target ring is used. -/
namespace ProjectB.LocalUnit
open Polynomial Finset
variable {A : Type*} [CommRing A]

def reduce (d : A) := Ideal.Quotient.mk (Ideal.span {d})

theorem unit_reduction (x d : A) :
    IsUnit (reduce d x) ↔ IsCoprime x d := by
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := hx.exists_right_inv
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective v
    have h : reduce d (1-x*u) = 0 := by
      rw [map_sub, map_one, map_mul, show reduce d u = v from hu, hv, sub_self]
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact ⟨u,a,by rw [mul_comm u, mul_comm a, ← ha, add_sub_cancel]⟩
  · intro h
    have w := h.map (reduce d)
    rw [show reduce d d = 0 from Ideal.Quotient.mk_singleton_self d] at w
    exact isCoprime_zero_right.mp w

/-- Degree and distinctness imply invertible differences even in nonreduced fibers. -/
theorem digit_difference {K : Type*} [Field K] (G a b : K[X]) (hG : Irreducible G)
    (ha : a.natDegree < G.natDegree) (hb : b.natDegree < G.natDegree)
    (hne : a ≠ b) (k : ℕ) :
    IsUnit (reduce (G^k) (a-b)) := by
  rw [unit_reduction]
  apply IsCoprime.pow_right
  apply IsCoprime.symm
  rw [hG.coprime_iff_not_dvd]
  exact fun h => (not_le.mpr ((natDegree_sub_le a b).trans_lt (max_lt ha hb)))
    (natDegree_le_of_dvd h (sub_ne_zero.mpr hne))

/-- A certificate modulo each prime dividing d suffices for d, with multiplicities. -/
theorem all_primes (x : A) (d : ℕ) (hd : 0 < d)
    (good : ∀ p : ℕ, p.Prime → p ∣ d → IsUnit (reduce (p : A) x)) :
    IsUnit (reduce (d : A) x) := by
  simp only [unit_reduction] at *
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases unit : d = 1
    · rw [unit, Nat.cast_one]
      exact isCoprime_one_right
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd unit
    have he := Nat.mul_div_cancel' hpd
    have hh : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
    have sub : d / p ∣ d := ⟨p,by rw [mul_comm, he]⟩
    have lower := ih (d / p) (Nat.div_lt_self hd hp.one_lt) hh
      (fun q hq hqd => good q hq (dvd_trans hqd sub))
    have z := (good p hp hpd).mul_right lower
    rwa [← Nat.cast_mul, he] at z

theorem factorial (x : A) (s : ℕ)
    (good : ∀ p : ℕ, p.Prime → p ≤ s → IsUnit (reduce (p : A) x)) :
    IsUnit (reduce (s.factorial : A) x) := by
  apply all_primes x _ (Nat.factorial_pos s)
  exact fun p hp h => good p hp ((Nat.Prime.dvd_factorial hp).mp h)


open Interpolation

/-- One fixed correction polynomial works for *all* sublists. The hypotheses
    describe the chosen CRT lifts in each prime fiber. Existence and cost
    of constructing those lifts are handled in the manuscript. -/
theorem simultaneous [Nontrivial A] {I : Type*} [DecidableEq I]
    (a : I → A) (s : Finset I) (hs : s.Nonempty)
    (fiber : ∀ p : ℕ, p.Prime → p ≤ s.card - 1 →
      ∃ (G : (ZMod p)[X]) (d : I → (ZMod p)[X]) (k : ℕ)
        (φ : (ZMod p)[X] →+* A ⧸ Ideal.span {(p : A)}),
        Irreducible G ∧ φ (G^k) = 0 ∧
        (∀ i ∈ s, φ (d i) = reduce (p : A) (a i) ∧ (d i).natDegree < G.natDegree) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≠ d j)) :
    ∃ (u : I → A) (H : A[X]), ∀ t ⊆ s, ∀ Y : A[X], Y.natDegree < t.card →
      (tree a s t u Y - H * (C ((s.card-1).factorial : A) * Y)) %ₘ Q a t = Y := by
  let D : A := ↑(s.card-1).factorial
  have good : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (reduce D (a i - a j)) := by
    intro i hi j hj hij
    apply factorial
    intro p hp hle
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨G,d,k,φ,irr,hG,hd,hne⟩ := fiber p hp hle
    obtain ⟨ei,li⟩ := hd i hi
    obtain ⟨ej,lj⟩ := hd j hj
    have hc := (unit_reduction _ _).mp
      (digit_difference (K := ZMod p) G (d i) (d j) irr li lj (hne i hi j hj hij) k)
    have mapped := hc.map φ
    rw [hG, map_sub, ei, ej, ← map_sub] at mapped
    exact isCoprime_zero_right.mp mapped
  obtain ⟨u,H,cert⟩ := fixed_certificate a s D hs good
  exact ⟨u,H,fun t ht Y hY => Interpolation.recover a s t u ht Y H D hY cert⟩

end ProjectB.LocalUnit
