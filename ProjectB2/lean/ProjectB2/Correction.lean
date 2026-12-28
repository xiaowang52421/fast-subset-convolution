import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-!
The scaled quotient correction in Appendix G. The two moduli are
monic of the same degree. The scalar multiplying the dividend may
be a zero divisor, so nothing here cancels that scalar.
-/

open Polynomial

namespace Astra.Lift

variable {R : Type*} [CommRing R]

theorem scaled_quotient (s : R) (P G : R[X]) (hg : G.Monic) :
    (C s * P) /ₘ G = C s * (P /ₘ G) := by
  nontriviality R
  have hsmall : (C s * (P %ₘ G)).degree < G.degree := by
    apply lt_of_le_of_lt (degree_mul_le _ _)
    have h : (C s).degree ≤ 0 := degree_C_le
    exact lt_of_le_of_lt (add_le_add_left h _)
      (by simpa only [zero_add] using degree_modByMonic_lt P hg)
  have split : C s * P = C s * (P %ₘ G) + G * (C s * (P /ₘ G)) := by
    rw [modByMonic_eq_sub_mul_div]
    ring
  rw [split, add_divByMonic, mul_divByMonic_cancel_left _ hg,
    (divByMonic_eq_zero_iff hg).mpr hsmall, zero_add]

theorem correction (P F G K : R[X]) (s : R)
    (hf : F.Monic) (hg : G.Monic) (hd : G.degree = F.degree)
    (hk : G - F = C s * K) :
    P %ₘ F = P %ₘ G + (K * ((C s * P) /ₘ G)) %ₘ F := by
  nontriviality R
  have hsmall : (P %ₘ G).degree < F.degree :=
    (degree_modByMonic_lt P hg).trans_eq hd
  have hr : (P %ₘ G) %ₘ F = P %ₘ G := by
    rw [modByMonic_eq_sub_mul_div, (divByMonic_eq_zero_iff hf).mpr hsmall,
        mul_zero, sub_zero]
  have hzero : (P - (P %ₘ G + K * ((C s * P) /ₘ G))) %ₘ F = 0 := by
    rw [modByMonic_eq_zero_iff_dvd hf]
    refine ⟨P /ₘ G, ?_⟩
    rw [scaled_quotient s P G hg, modByMonic_eq_sub_mul_div]
    calc
      _ = (G - C s * K) * (P /ₘ G) := by ring
      _ = _ := by rw [← hk, sub_sub_cancel]
  rw [sub_modByMonic, add_modByMonic, hr] at hzero
  exact sub_eq_zero.mp hzero

end Astra.Lift
