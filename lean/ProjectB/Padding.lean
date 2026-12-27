import ProjectB.Clock
import ProjectB.Flags

/-! A longer cyclic clock padded by identities, and the commutator
    extracting a proper interval of edges carrying the constant. -/
namespace ProjectB.Padding
open ProjectB.Clock ProjectB.Flags
variable {A : Type} [Ring A]

def padded (X Y : A) (a b r i : ℕ) : A :=
  let j := i % (a+b+r)
  if j < a then X else if j < a+b then Y else 1

lemma periodic (X Y : A) (a b r i : ℕ) :
    padded X Y a b r (i+(a+b+r)) = padded X Y a b r i := by
  simp [padded, Nat.add_mod_right]

lemma compatible {X Y : A} (xy : Commute X Y) (a b r i j : ℕ) :
    Commute (padded X Y a b r i) (padded X Y a b r j) := by
  simp only [padded]
  split_ifs <;> first | exact xy | exact xy.symm | exact Commute.one_left _ | exact Commute.one_right _ | exact Commute.refl _

theorem turn {X Y : A} (xy : Commute X Y) (a b r i : ℕ) (hd : 0 < a+b+r) :
    chain (padded X Y a b r) i (a+b+r) = X^a * Y^b := by
  induction i with
  | zero =>
    let w := padded X Y a b r
    have hx : chain w 0 a = X^a := by
      apply chain_constant
      intro j _ hj
      simp [w, padded, Nat.mod_eq_of_lt (show j < a+b+r by omega), show j < a by omega]
    have hy : chain w a b = Y^b := by
      apply chain_constant
      intro j hj h
      simp [w, padded, Nat.mod_eq_of_lt (show j < a+b+r by omega), not_lt.mpr hj, h]
    have hi : chain w (a+b) r = 1^r := by
      apply chain_constant
      intro j hj h
      simp [w, padded, Nat.mod_eq_of_lt h, not_lt.mpr hj, show ¬j < a by omega]
    rw [chain_join, chain_join, Nat.zero_add, Nat.zero_add, hx, hy, hi, one_pow, mul_one]
  | succ i ih =>
    rw [rotate hd (compatible xy a b r) (periodic X Y a b r), ih]

theorem restores {X Y : A} (xy : Commute X Y) (a b r : ℕ) (hd : 0 < a+b+r)
    (z : ℕ → A) (per : ∀ i, z (i+(a+b+r)) = z i) (i : ℕ) :
    (shift (padded X Y a b r))^[a+b+r] z i = X^a * Y^b * z i := by
  rw [power_action, turn xy a b r i hd, per]

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

/-- It suffices to check potential differences only on included edges. -/
theorem extract (d : I → ℕ) (Y : Matrix I I A)
    (step : ∀ i j, Y i j ≠ 0 → d i = d j + 1) :
    bracket (diagonal (fun i => (d i : A))) Y = Y := by
  ext i j
  rw [bracket, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  by_cases h : Y i j = 0
  · simp [h]
  · rw [step i j h, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        (Nat.cast_commute (d j) (Y i j)).eq, add_sub_cancel_left]

end ProjectB.Padding
