import ProjectB.Skew

/-! Clock identities for a circuit, allowing children shared by many parents. -/
namespace ProjectB.Clock
variable {A R : Type} [Ring A] [CommRing R] [Algebra R A]

section SumGate
variable {S Z X Y C : A} {d : ℕ}

theorem sum_preserves (s : Commute C S) (z : Commute C Z) (x : Commute C X)
    (y : Commute C Y) : Commute C (S*X + Z*Y) :=
  (s.mul_right x).add_right (z.mul_right y)

theorem sum_gate {T : Type} [CommRing T] [IsDomain T] (φ : T →+* R)
    {q : T} (hq : IsPrimitiveRoot q d) (hd : 0 < d)
    (sx : Commute S X) (sy : Commute S Y) (zx : Commute Z X)
    (zy : Commute Z Y) (xy : Commute X Y)
    (sd : S^d = 1) (zd : Z^d = 1) (twist : Z*S = φ q • (S*Z)) :
    (S*X + Z*Y)^d = X^d + Y^d := by
  have h : Z*Y*(S*X) = φ q • (S*X*(Z*Y)) := by
    rw [sy.symm.mul_mul_mul_comm, twist, smul_mul_assoc, xy.symm.eq,
        zx.mul_mul_mul_comm S Y]
  rw [skew_sum_pow φ hq hd h, sx.mul_pow, zy.mul_pow, sd, zd, one_mul, one_mul]
end SumGate

section ProductGate
/-- Row i of a weighted cyclic shift uses the next register. -/
def edge (X Y : A) (a b i : ℕ) := if i % (a+b) < a then X else Y

def chain (w : ℕ → A) (i : ℕ) : ℕ → A
  | 0 => 1
  | n+1 => w i * chain w (i+1) n

lemma chain_next (w : ℕ → A) (i n : ℕ) :
    chain w i (n+1) = w i * chain w (i+1) n := rfl

omit [Ring A] in
lemma edge_periodic (X Y : A) (a b i : ℕ) :
    edge X Y a b (i+(a+b)) = edge X Y a b i := by
  simp [edge, Nat.add_mod_right]

lemma edge_commutes {X Y : A} (xy : Commute X Y) (a b i j : ℕ) :
    Commute (edge X Y a b i) (edge X Y a b j) := by
  unfold edge
  split_ifs <;> first | exact xy | exact xy.symm | exact Commute.refl _

lemma chain_commutes {C : A} {w : ℕ → A} (h : ∀ i, Commute C (w i)) (i n : ℕ) :
    Commute C (chain w i n) := by
  induction n generalizing i with
  | zero => rw [chain]; exact Commute.one_right _
  | succ n ih => rw [chain]; exact (h i).mul_right (ih (i+1))

lemma chain_join (w : ℕ → A) (i a b : ℕ) :
    chain w i (a+b) = chain w i a * chain w (i+a) b := by
  induction a generalizing i with
  | zero => simp [chain]
  | succ a ih =>
    rw [Nat.succ_add, chain, ih, chain_next w i a, mul_assoc, show i+1+a=i+(a+1) by omega]

lemma chain_constant {w : ℕ → A} (x : A) (i n : ℕ)
    (h : ∀ j, i ≤ j → j < i+n → w j = x) :
    chain w i n = x^n := by
  induction n generalizing i with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, h i le_rfl (by omega), ih (i+1) (by
      intro j h1 h2
      exact h j (by omega) (by omega)), pow_succ']

lemma rotate {w : ℕ → A} {d : ℕ} (hd : 0 < d) (h : ∀ i j, Commute (w i) (w j))
    (hp : ∀ i, w (i+d) = w i) (i : ℕ) :
    chain w (i+1) d = chain w i d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [chain_join w (i+1) n 1, chain_next w (i+1+n) 0, show chain w (i+1+n+1) 0 = 1 by rfl, mul_one,
    show i+1+n=i+(n+1) by omega, hp, chain_next w i n, (chain_commutes (h i) (i+1) n).eq]

theorem product_gate {X Y : A} (xy : Commute X Y) (a b i : ℕ) (hd : 0 < a+b) :
    chain (edge X Y a b) i (a+b) = X^a * Y^b := by
  induction i with
  | zero =>
    rw [chain_join, Nat.zero_add]
    congr 1
    · apply chain_constant
      intro j _ hj
      rw [edge, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
    · apply chain_constant
      intro j hj htop
      rw [edge, Nat.mod_eq_of_lt htop, ite_eq_right (by omega)]
  | succ i ih =>
    rw [rotate hd (edge_commutes xy a b) (edge_periodic X Y a b), ih]

def shift (w : ℕ → A) (z : ℕ → A) (i : ℕ) := w i * z (i+1)

theorem power_action (w z : ℕ → A) (n i : ℕ) :
    (shift w)^[n] z i = chain w i n * z (i+n) := by
  induction n generalizing i with
  | zero => simp [chain]
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift, ih, chain, mul_assoc,
      show i+1+n=i+(n+1) by omega]

theorem clock_restored {X Y : A} (xy : Commute X Y) (a b : ℕ) (hd : 0 < a+b)
    (z : ℕ → A) (per : ∀ i, z (i+(a+b)) = z i) (i : ℕ) :
    (shift (edge X Y a b))^[a+b] z i = X^a * Y^b * z i := by
  rw [power_action,product_gate xy a b i hd,per]

theorem product_preserves {C X Y : A} (x : Commute C X) (y : Commute C Y)
    (a b : ℕ) (z : ℕ → A) :
    shift (edge X Y a b) (fun i => C * z i) =
      fun i => C * shift (edge X Y a b) z i := by
  funext i
  have h : Commute C (edge X Y a b i) := by
    unfold edge
    split <;> assumption
  exact (h.left_comm _).symm
end ProductGate
end ProjectB.Clock
