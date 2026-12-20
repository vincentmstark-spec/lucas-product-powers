/-
Elementary valuation estimates for odd exponents.
-/
import LucasSpectral

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace LucasSpectral
set_option autoImplicit false
set_option maxHeartbeats 800000

lemma lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [lucas]; omega

lemma roots (p : Nat.Primes) :
    ∃ α β : PadicAlgCl p.val, α^2 = α+1 ∧ β^2 = β+1 ∧ α+β=1 ∧
      ∀ n, (lucas n : PadicAlgCl p.val) = α^n + β^n := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (5 : PadicAlgCl p.val) (show 0 < 2 by decide)
  let α := (1+c)/2
  let β := (1-c)/2
  have ha : α^2 = α+1 := by dsimp [α]; linear_combination hc/4
  have hb : β^2 = β+1 := by dsimp [β]; linear_combination hc/4
  have ht : α+β=1 := by dsimp [α,β]; ring
  refine ⟨α,β,ha,hb,ht,?_⟩
  intro n
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas, ht]
  | more n h0 h1 =>
    rw [lucas, Nat.cast_add, h1, h0, pow_add α n 2, pow_add β n 2, ha, hb]
    ring

lemma binomial_error {p : Nat.Primes} {x : PadicAlgCl p.val} {e : ℝ}
    (he : 0 < e) (hx : VExact p.val (x-1) e) (k : ℕ) :
    VBound p.val (x^k - 1 - (k : PadicAlgCl p.val) * (x-1)) (e+e) := by
  have hxx : VBound p.val x 0 := by
    simpa using (hx.bound.mono he.le).add (VExact.one (p := p.val)).bound
  induction k with
  | zero => simpa using (VBound.zero (K := PadicAlgCl p.val) (p := p.val) (a := e+e))
  | succ k ih =>
    have h1 := ih.mul hxx
    have h2 := (VBound.natCast (p := p.val) (K := PadicAlgCl p.val) k).mul
      (hx.bound.mul hx.bound)
    rw [add_zero] at h1
    rw [zero_add] at h2
    apply (h1.add h2).congr
    rw [pow_succ, Nat.cast_succ]
    ring

lemma lift_coprime {p : Nat.Primes} {x : PadicAlgCl p.val} {e : ℝ}
    (he : 0 < e) (hx : VExact p.val (x-1) e) {k : ℕ} (hk : ¬p.val ∣ k) :
    VExact p.val (x^k-1) e := by
  have hk0 : k ≠ 0 := by intro h; apply hk; simp [h]
  have ha := (VExact.natCast (p := p.val) hk0).mul hx
  rw [padicValNat.eq_zero_of_not_dvd hk, Nat.cast_zero, zero_add] at ha
  have hh := ha.add_of_lt (binomial_error he hx k) (by linarith)
  rwa [add_sub_cancel] at hh

/-- At any odd prime dividing L_n, the value of u^(2n)-1 has the same valuation. -/
lemma twice_val {p : Nat.Primes} (hp : p.val ≠ 2) {n : ℕ}
    {u : PadicAlgCl p.val} {e : ℝ} (he : 0 < e) (hx : VExact p.val (u^n+1) e) :
    VExact p.val (u^(2*n)-1) e := by
  have ht : VExact p.val (2 : PadicAlgCl p.val) 0 := by
    simpa [hp] using (VExact.two (p := p.val))
  have h := ht.sub_of_lt hx.bound he
  have hw : VExact p.val (u^n-1) 0 := by
    rw [show u^n-1 = -(2 - (u^n+1)) by ring]
    exact h.neg
  have hmul := hw.mul hx
  rw [zero_add, mul_comm, ← sq_sub_sq, one_pow, ← pow_mul, Nat.mul_comm] at hmul
  exact hmul

lemma lucas_val {p : Nat.Primes} {α β : PadicAlgCl p.val}
    (hβ : VExact p.val β 0)
    (ht : ∀ n, (lucas n : PadicAlgCl p.val) = α^n + β^n) (n : ℕ) :
    VExact p.val ((α/β)^n+1) (padicValNat p.val (lucas n)) := by
  have he := (VExact.natCast (p := p.val) (lucas_pos n).ne').div (hβ.pow n)
  rw [mul_zero, sub_zero, ht, add_div, div_self (pow_ne_zero n hβ.ne), ← div_pow] at he
  exact he

lemma joint_val {p : Nat.Primes} (hp : p.val ≠ 2) {m n : ℕ} (hm : ¬p.val ∣ m)
    (hn : ¬p.val ∣ n) (h1 : 0 < padicValNat p.val (lucas m))
    (h2 : 0 < padicValNat p.val (lucas n)) :
    padicValNat p.val (lucas m) = padicValNat p.val (lucas n) := by
  obtain ⟨α,β,_,hb,_,ht⟩ := roots p
  have hβ := unit_of_quadratic hb
  have a := twice_val hp (by exact_mod_cast h1) (lucas_val hβ ht m)
  have b := twice_val hp (by exact_mod_cast h2) (lucas_val hβ ht n)
  have c := lift_coprime (by exact_mod_cast h1) a hn
  have d := lift_coprime (by exact_mod_cast h2) b hm
  rw [← pow_mul, show 2*m*n=2*n*m by ring, pow_mul] at c
  exact_mod_cast c.unique d

lemma small_shared {p : Nat.Primes} {m n q a : ℕ} (hp : 7 ≤ p.val)
    (hq : q.Prime) (hq3 : 3 ≤ q)
    (hprod : lucas m * lucas n = a^q)
    (h1 : 0 < padicValNat p.val (lucas n)) (h2 : padicValNat p.val (lucas n) ≤ 2) :
    p.val ∣ max m 1 ∨ p.val ∣ n := by
  have hd : q ∣ padicValNat p.val (lucas m) + padicValNat p.val (lucas n) := by
    rw [← padicValNat.mul (lucas_pos m).ne' (lucas_pos n).ne', hprod, padicValNat.pow]
    exact dvd_mul_right q _
  have hnd : ¬q ∣ padicValNat p.val (lucas n) :=
    fun h => (not_le_of_gt (by omega)) (Nat.le_of_dvd h1 h)
  have hm0 : 0 < padicValNat p.val (lucas m) := by
    by_contra! h
    rw [show padicValNat p.val (lucas m) = 0 by omega, zero_add] at hd
    exact hnd hd
  have hm : 0 < m := by
    by_contra! h
    have hne : ¬p.val ∣ 2 := fun hh => (by have := Nat.le_of_dvd (by decide) hh; omega)
    rw [show m = 0 by omega, lucas, padicValNat.eq_zero_of_not_dvd hne] at hm0
    omega
  rw [max_eq_left hm]
  by_contra! h
  have he := joint_val (p := p) (by omega) h.1 h.2 hm0 h1
  rw [he, ← two_mul] at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  · have := Nat.le_of_dvd (by decide) hd
    omega
  · exact hnd hd

lemma lift_three_base {p : Nat.Primes} (hp : p.val = 3) {x : PadicAlgCl p.val}
    {e : ℝ} (he : 1 ≤ e) (hx : VExact p.val (x-1) e) :
    VExact p.val (x^3 - 1) (1+e) := by
  have ht : VExact p.val (3 : PadicAlgCl p.val) 1 := by
    simpa [hp] using (VExact.prime (p := p.val) Nat.prime_three)
  have h1 := ht.mul hx
  have h2 := h1.mul hx
  have h3 := (hx.mul hx).mul hx
  have h4 := (h1.add_of_lt h2.bound (by linarith)).add_of_lt h3.bound (by linarith)
  convert h4 using 1
  ring

lemma lift_three {p : Nat.Primes} (hp : p.val = 3) {x : PadicAlgCl p.val}
    (hx : VExact p.val (x-1) 1) (n : ℕ) (hn : n ≠ 0) :
    VExact p.val (x^n - 1) (1 + padicValNat p.val n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p.val ∣ n
    · obtain ⟨k,rfl⟩ := h
      have hk : k ≠ 0 := right_ne_zero_of_mul hn
      have hlt : k < p.val * k := by rw [hp]; omega
      have h1 := ih k hlt hk
      have h2 := lift_three_base hp (by simp) h1
      rw [show p.val*k=k*3 by rw [hp, mul_comm], pow_mul,
          padicValNat.mul hk (by decide), show padicValNat p.val 3 = 1 by
            rw [← hp, padicValNat.self p.property.one_lt], Nat.cast_add, Nat.cast_one, add_comm _ (1:ℝ)]
      exact h2
    · rw [padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero, add_zero]
      exact lift_coprime (by norm_num) hx h

lemma val_three (n : ℕ) (hn : 0 < n) :
    padicValNat 3 (lucas n) ≤ 1 + padicValNat 3 n := by
  let p : Nat.Primes := ⟨3,Nat.prime_three⟩
  change padicValNat p.val (lucas n) ≤ 1 + padicValNat p.val n
  by_cases h : padicValNat p.val (lucas n) = 0
  · omega
  have hp : p.val = 3 := rfl
  obtain ⟨α,β,_,hb,_,ht⟩ := roots p
  have hβ := unit_of_quadratic hb
  have he := lucas_val hβ ht 2
  rw [show lucas 2 = 3 by rfl, show padicValNat p.val 3 = 1 by
        rw [← hp, padicValNat.self p.property.one_lt], Nat.cast_one] at he
  have h4 := twice_val (p := p) (by decide) (by norm_num) he
  have ha := lift_three hp h4 n hn.ne'
  have hv : 0 < (padicValNat p.val (lucas n) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hc := twice_val (p := p) (by decide) hv (lucas_val hβ ht n)
  have hd := lift_coprime (p := p) (k := 2) hv hc (by decide)
  rw [← pow_mul, show 2*n*2=2*2*n by ring, pow_mul] at hd
  exact le_of_eq (by exact_mod_cast hd.unique ha)

end LucasSpectral
