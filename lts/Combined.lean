/-
Vincent M. Stark, 20 December 2026. Developed with OpenAI Codex (GPT-6).
Source https://mathoverflow.net/questions/485037
Preprint https://github.com/vincentmstark-spec/lucas-product-powers/releases/tag/v1.0.0
Full formal proof https://github.com/vincentmstark-spec/lucas-product-powers/releases/tag/v1.1.0
The prime-divisor estimate uses the OpenAI spectral inequality, distributed in
Siddhartha Mahajan's Surányi project. See the preprint for credits, including
Bugeaud, Luca, Mignotte and Siksek for the Fibonacci classification and
McDaniel and Ribenboim for the square cases.
-/
import OMAStatements.S_mo_485037
import LucasSpectralLibrary

namespace OMA.R_mo_485037_R2

open OMA.S_mo_485037
open Nat (fib)

/-! ## 6. Fibonacci and Lucas identities -/

section
/- Elementary identities used in both square classifications. -/
namespace Sun
open Nat (fib)

lemma Lpos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [lucas]; omega

lemma Lgt (n : ℕ) (hn : 2 ≤ n) : 3 ≤ lucas n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, lucas]
  cases m with
  | zero => decide
  | succ m => rw [show m.succ+1=m+2 by rfl, lucas]; have := Lpos m; have := Lpos (m+1); omega

lemma Lformula (n : ℕ) : lucas n + fib n = 2 * fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 =>
    rw [lucas, Nat.fib_add_two (n := n+1), Nat.fib_add_two (n := n)]
    rw [Nat.fib_add_two] at h1
    omega

lemma fib_twice (n : ℕ) : fib (2*n) = fib n * lucas n := by
  rw [Nat.fib_two_mul, ← Lformula n, Nat.add_sub_cancel]

lemma fib_add_cast {R : Type*} [CommRing R] (m n : ℕ) :
    (fib (m+n) : R) = fib m * (fib (n+1) : R) +
      ((fib (m+1) : R) - fib m) * fib n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← Nat.add_assoc, Nat.fib_add, Nat.fib_add_two]
    push_cast
    ring

lemma Lcast {R : Type*} [CommRing R] (n : ℕ) :
    (lucas n : R) = 2 * fib (n+1) - (fib n : R) := by
  apply eq_sub_of_add_eq
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun t : ℕ => (t : R)) (Lformula n)

lemma cassini {R : Type*} [CommRing R] (n : ℕ) :
    (fib (n+1) : R)^2 - fib (n+1) * (fib n : R) - (fib n : R)^2 = (-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

lemma Ldouble {R : Type*} [CommRing R] (n : ℕ) :
    (lucas (2*n) : R) + 2 * (-1)^n = (lucas n : R)^2 := by
  rw [Lcast, Lcast, fib_twice, two_mul n, Nat.fib_add, Nat.cast_mul, Lcast]
  push_cast
  linear_combination -2 * cassini (R := R) n

lemma Lproduct {R : Type*} [CommRing R] (m n : ℕ) :
    (lucas (m+2*n) : R) + (-1)^n * (lucas m : R) = (lucas (m+n) : R) * (lucas n : R) := by
  rw [Lcast, Lcast, Lcast, Lcast, Nat.fib_add, Nat.fib_add, fib_add_cast m (2*n),
      fib_add_cast m n, fib_twice, two_mul n, Nat.fib_add, Nat.cast_mul, Lcast]
  push_cast
  simp only [Lcast]
  linear_combination ((fib m : R) - 2 * fib (m+1)) * cassini (R := R) n

lemma Ltriple {R : Type*} [CommRing R] (n : ℕ) :
    (lucas (3*n) : R) = (lucas n : R) * ((lucas n : R)^2 - 3 * (-1)^n) := by
  have h := Lproduct (R := R) n n
  rw [show n+2*n=3*n by omega, ← two_mul n] at h
  linear_combination h + (lucas n : R) * Ldouble (R := R) n

lemma FgcdL (n : ℕ) : Nat.gcd (fib n) (lucas n) ∣ 2 := by
  let g := Nat.gcd (fib n) (lucas n)
  have hg : g ∣ fib n := Nat.gcd_dvd_left _ _
  have hl : g ∣ lucas n := Nat.gcd_dvd_right _ _
  have hc : Nat.Coprime g (fib (n+1)) := (Nat.fib_coprime_fib_succ n).of_dvd_left hg
  have h : g ∣ 2 * fib (n+1) := by rw [← Lformula]; exact dvd_add hl hg
  exact hc.dvd_of_dvd_mul_right h

lemma Lperiod (k d : ℕ) (h0 : lucas d % k = lucas 0 % k)
    (h1 : lucas (d+1) % k = lucas 1 % k) (n : ℕ) :
    lucas (d+n) % k = lucas n % k := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ha hb =>
    rw [← Nat.add_assoc]
    change (lucas (d+n+1) + lucas (d+n)) % k = (lucas (n+1) + lucas n) % k
    rw [Nat.add_mod, Nat.add_mod (lucas (n+1)) (lucas n)]
    rw [← Nat.add_assoc] at hb
    rw [ha, hb]

lemma Lperiodic (k d : ℕ) (hd : 0 < d) (h0 : lucas d % k = lucas 0 % k)
    (h1 : lucas (d+1) % k = lucas 1 % k) (n : ℕ) : lucas n % k = lucas (n%d) % k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < d
    · rw [Nat.mod_eq_of_lt h]
    · have e := Lperiod k d h0 h1 (n-d)
      rw [Nat.add_sub_of_le (by omega : d ≤ n)] at e
      rw [e, ih (n-d) (by omega), show (n-d)%d = n%d by
        have hh := Nat.add_mod_right (n-d) d
        rw [Nat.sub_add_cancel (by omega : d ≤ n)] at hh
        exact hh.symm]

lemma Lmod8 (n : ℕ) : lucas n % 8 = lucas (n%12) % 8 := Lperiodic 8 12 (by decide) (by decide) (by decide) n

lemma Lmod16 (n : ℕ) : lucas n % 16 = lucas (n%24) % 16 :=
  Lperiodic 16 24 (by decide) (by decide) (by decide) n

lemma Lmod3 (n : ℕ) : lucas n % 3 = lucas (n%8) % 3 :=
  Lperiodic 3 8 (by decide) (by decide) (by decide) n

end Sun

end

/-! ## 7. Negation periods modulo primes congruent to 3 modulo 4 -/

section
/- Negation periods modulo primes that are 3 modulo 4. -/
namespace Sun
open Nat (fib)

variable {p m n d k : ℕ} {a b : ZMod p}

lemma Scale.shift (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = a)) (m : ℕ) :
    (fib (n+m) : ZMod p) = a * fib m ∧ (fib (n+m+1) : ZMod p) = a * fib (m+1) := by
  rw [fib_add_cast n m, Nat.fib_add]
  push_cast
  simp [h.1,h.2]

lemma Scale.shiftL (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = a)) (m : ℕ) :
    (lucas (n+m) : ZMod p) = a * lucas m := by
  rw [Lcast,Lcast, (Scale.shift h m).1,(Scale.shift h m).2]
  ring

lemma Scale.add (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = a)) (h' : ((fib m : ZMod p) = 0 ∧ (fib (m+1) : ZMod p) = b)) :
    ((fib (n+m) : ZMod p) = 0 ∧ (fib ((n+m)+1) : ZMod p) = (a*b)) := by
  rw [(Scale.shift h m).1,(Scale.shift h m).2,h'.1,h'.2,mul_zero]
  exact ⟨rfl,rfl⟩

lemma Scale.mul (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = a)) (k : ℕ) :
    ((fib (n*k) : ZMod p) = 0 ∧ (fib ((n*k)+1) : ZMod p) = (a^k)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,pow_succ]; exact Scale.add ih h

lemma Scale.back (h : ((fib (n+d) : ZMod p) = 0 ∧ (fib ((n+d)+1) : ZMod p) = a)) :
    (fib n : ZMod p) = -a * (-1)^d * fib d ∧
    (lucas n : ZMod p) = a * (-1)^d * lucas d := by
  have h1 := h.1
  have h2 := h.2
  rw [fib_add_cast] at h1
  rw [Nat.fib_add] at h2
  push_cast at h2
  have h3 := cassini (R := ZMod p) d
  have he : ((-1 : ZMod p)^d)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  have hu : (fib n : ZMod p)*(-1)^d = -a * fib d := by
    linear_combination (fib (d+1) : ZMod p) * h1 - (fib d : ZMod p) * h2 -
      (fib n : ZMod p) * h3
  have hv : (fib (n+1) : ZMod p)*(-1)^d = a * (fib (d+1) - (fib d : ZMod p)) := by
    linear_combination -(fib d : ZMod p) * h1 +
      ((fib (d+1) : ZMod p) - fib d) * h2 - (fib (n+1) : ZMod p) * h3
  constructor
  · linear_combination (-1 : ZMod p)^d * hu - (fib n : ZMod p) * he
  · rw [Lcast,Lcast]
    linear_combination 2 * (-1 : ZMod p)^d * hv - (-1 : ZMod p)^d * hu -
      (2*(fib (n+1) : ZMod p) - fib n) * he

lemma scale_of_L (h : (lucas d : ZMod p) = 0) :
    ((fib (2*d) : ZMod p) = 0 ∧ (fib ((2*d)+1) : ZMod p) = (-((-1)^d))) := by
  constructor
  · rw [fib_twice, Nat.cast_mul, h, mul_zero]
  · rw [Nat.fib_two_mul_add_one]
    push_cast
    rw [Lcast] at h
    linear_combination (fib (d+1) : ZMod p) * h - cassini (R := ZMod p) d

lemma scale_of_F (h : (fib d : ZMod p) = 0) :
    ((fib (2*d) : ZMod p) = 0 ∧ (fib ((2*d)+1) : ZMod p) = ((-1)^d)) := by
  constructor
  · rw [fib_twice, Nat.cast_mul, h, zero_mul]
  · have h' := cassini (R := ZMod p) d
    rw [Nat.fib_two_mul_add_one]
    push_cast
    simpa [h] using h'

lemma prime_three_mod_four (n : ℕ) (hn : n%4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : p%4 = 3
    · exact ⟨p,hp,h,dvd_mul_right _ _⟩
    have hk : 0 < k := by by_contra! h0; simp [show k=0 by omega] at hn
    have hlt : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
    have ht : k%4=3 := by
      rw [Nat.mul_mod] at hn
      have : p%4=0 ∨ p%4=1 ∨ p%4=2 := by omega
      rcases this with q|q|q <;> rw [q] at hn <;> omega
    obtain ⟨r,hr,h3,hd⟩ := ih k hlt ht
    exact ⟨r,hr,h3,dvd_trans hd (dvd_mul_left _ _)⟩

lemma Lpow_mod (k : ℕ) : lucas (2^(k+1)) % 4 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : Even (2^(k+1)) := by rw [pow_succ]; rw [mul_comm]; exact even_two_mul _
    have ha := Ldouble (R := ZMod 4) (2^(k+1))
    have hb : (lucas (2^(k+1)) : ZMod 4) = 3 := by
      exact (ZMod.natCast_eq_natCast_iff' _ 3 _).mpr ih
    rw [hb,he.neg_one_pow] at ha
    rw [show 2^(k.succ+1)=2*2^(k+1) by rw [pow_succ _ k.succ, mul_comm]]
    apply (ZMod.natCast_eq_natCast_iff' _ 3 _).mp
    have hb' : (3:ZMod 4)^2 = (↑(3 : ℕ) : ZMod 4) + 2*1 := by decide
    exact add_right_cancel (ha.trans hb')

lemma has_neg_scale (n : ℕ) (hn : 0 < n) (h4 : n%4=0) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = (-1)) := by
  obtain ⟨k,t,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hk : 2 ≤ k := by
    have ht := Nat.odd_iff.mp ho
    by_contra! h
    interval_cases k <;> norm_num at he <;> omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  obtain ⟨p,hp,h3,hpd⟩ := prime_three_mod_four _ (Lpow_mod j)
  have hL := scale_of_L ((ZMod.natCast_eq_zero_iff _ _).mpr hpd)
  have hE : Even (2^(j+1)) := by rw [pow_succ]; rw [mul_comm]; exact even_two_mul _
  have hT := Scale.mul hL t
  rw [hE.neg_one_pow, ho.neg_one_pow] at hT
  rw [he, pow_succ _ (j+1), mul_comm (2^(j+1)) 2]
  exact ⟨p,hp,h3,hT⟩

lemma negScale_ne (hp : p%4 = 3) (h : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = (-1))) (h' : ((fib n : ZMod p) = 0 ∧ (fib (n+1) : ZMod p) = 1)) : False := by
  have he : (-1 : ZMod p) = 1 := h.2.symm.trans h'.2
  have hd : p ∣ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_ofNat, show (2:ZMod p) = 1 + 1 by ring]
    exact neg_eq_iff_add_eq_zero.mp he
  have := Nat.le_of_dvd (by decide) hd
  omega

end Sun

end

/-! ## 8. Congruence obstructions for odd multipliers -/

section
/- If an odd multiplier is not one, one of n±d gives a negative
   identity matrix unless the Lucas indices are both odd and
   in opposite classes modulo 4. -/
namespace Sun
open Nat (fib)

lemma F_block {p d r : ℕ} (hp : p%4=3) (h : ((fib (d*(2*r)) : ZMod p) = 0 ∧ (fib ((d*(2*r))+1) : ZMod p) = (-1)))
    (he : Even (d*r)) : (fib d : ZMod p) ≠ 0 := by
  intro e
  have ht := Scale.mul (scale_of_F e) r
  rw [← pow_mul, he.neg_one_pow, show 2*d*r=d*(2*r) by ring] at ht
  exact negScale_ne hp h ht

lemma L_block {p d r : ℕ} (hp : p%4=3) (h : ((fib (d*(4*r)) : ZMod p) = 0 ∧ (fib ((d*(4*r))+1) : ZMod p) = (-1))) :
    (lucas d : ZMod p) ≠ 0 := by
  intro e
  have ht := Scale.mul (scale_of_L e) (2*r)
  rw [pow_mul, neg_sq, ← pow_mul (-1 : ZMod p) d 2, Nat.mul_comm d 2, pow_mul (-1 : ZMod p) 2 d] at ht
  norm_num at ht
  rw [show 2*d*(2*r)=d*(4*r) by ring] at ht
  exact negScale_ne hp h ht

lemma Fodd_exclude {n d r x : ℕ} (h : d < n) (he : n = d*(2*r+1))
    (hx : fib n * fib d = x^2) : False := by
  by_cases hv : Even (d*r)
  · have hi : n = d*(2*r)+d := by rw [he]; ring
    have h4 : d*(2*r)%4=0 := by
      rw [show d*(2*r)=2*(d*r) by ring]
      rw [Nat.even_iff] at hv
      omega
    obtain ⟨p,hp,h3,hn⟩ := has_neg_scale (d*(2*r)) (by omega) h4
    let _ : Fact p.Prime := ⟨hp⟩
    have hnz := F_block (d := d) h3 hn hv
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
    rw [← Nat.cast_pow, ← hx, Nat.cast_mul, hi, (Scale.shift hn d).1]
    ring
  · have ho : Odd d := by
      rcases Nat.even_or_odd d with h|h
      · exact False.elim (hv (h.mul_right _))
      · exact h
    have hu : Even (d*(r+1)) := by
      rw [Nat.even_iff, Nat.mul_add, Nat.mul_one]
      rw [Nat.even_iff] at hv
      rw [Nat.odd_iff] at ho
      omega
    have hi : n+d = d*(2*(r+1)) := by rw [he]; ring
    have h4 : (n+d)%4=0 := by
      rw [hi, show d*(2*(r+1))=2*(d*(r+1)) by ring]
      rw [Nat.even_iff] at hu
      omega
    obtain ⟨p,hp,h3,hn⟩ := has_neg_scale (n+d) (by omega) h4
    let _ : Fact p.Prime := ⟨hp⟩
    have hnz := F_block (d := d) h3 (hi ▸ hn) hu
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
    rw [← Nat.cast_pow, ← hx, Nat.cast_mul, (Scale.back hn).1, ho.neg_one_pow]
    ring

lemma Lodd_exclude {n d r x : ℕ} (h : d < n) (he : n = d*(2*r+1))
    (hx : lucas n * lucas d = x^2) : Odd d ∧ Odd r := by
  rcases Nat.even_or_odd' r with ⟨t,ht|ht⟩
  · have hi : n = d*(4*t)+d := by rw [he,ht]; ring
    have h4 : d*(4*t)%4=0 := by rw [show d*(4*t)=4*(d*t) by ring]; omega
    obtain ⟨p,hp,h3,hn⟩ := has_neg_scale (d*(4*t)) (by omega) h4
    let _ : Fact p.Prime := ⟨hp⟩
    have hnz := L_block (d := d) h3 hn
    exfalso
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
    rw [← Nat.cast_pow, ← hx, Nat.cast_mul, hi, Scale.shiftL hn d]
    ring
  · refine ⟨?_,⟨t,ht⟩⟩
    rcases Nat.even_or_odd d with hd|hd
    · have hi : n+d = d*(4*(t+1)) := by rw [he,ht]; ring
      have h4 : (n+d)%4=0 := by rw [hi, show d*(4*(t+1))=4*(d*(t+1)) by ring]; omega
      obtain ⟨p,hp,h3,hn⟩ := has_neg_scale (n+d) (by omega) h4
      let _ : Fact p.Prime := ⟨hp⟩
      have hnz := L_block (d := d) (r := t+1) h3 (hi ▸ hn)
      exfalso
      apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
      rw [← Nat.cast_pow, ← hx, Nat.cast_mul, (Scale.back hn).2, hd.neg_one_pow]
      ring
    · exact hd

lemma Lzero_exclude {n x : ℕ} (hn : 0 < n) (h4 : n%4=0)
    (hx : lucas n * 2 = x^2) : False := by
  obtain ⟨p,hp,h3,hs⟩ := has_neg_scale n hn h4
  let _ : Fact p.Prime := ⟨hp⟩
  have hv := Scale.shiftL hs 0
  rw [Nat.add_zero, lucas, Nat.cast_ofNat] at hv
  have hnz : (2:ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp he
    have := Nat.le_of_dvd (by decide) hd
    omega
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hnz _ h3
  rw [← Nat.cast_pow, ← hx, Nat.cast_mul, Nat.cast_ofNat, hv]
  ring

end Sun

end

/-! ## 9. Coprime factors and square quotients -/

section
namespace Sun

lemma coprime_power {u v z q : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) (hp : u * v = z^q) : ∃ x : ℕ, u = x^q := by
  refine ⟨∏ p ∈ u.primeFactors, p ^ z.factorization p, ?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hu.ne').trans ?_
  apply Finset.prod_congr rfl
  intro p h
  have hnot : ¬ p ∣ v := fun h' =>
    (Nat.prime_of_mem_primeFactors h).ne_one
      ((hc.of_dvd_left (Nat.dvd_of_mem_primeFactors h)).eq_one_of_dvd h')
  have he := congrArg (fun t : ℕ => t.factorization p) hp
  rw [Nat.factorization_mul hu.ne' hv.ne', Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, Nat.factorization_eq_zero_of_not_dvd hnot, add_zero] at he
  rw [he, ← pow_mul, Nat.mul_comm q]

lemma unscale_square {g u v z : ℕ} (hg : 0 < g)
    (h : (g*u) * (g*v) = z^2) : ∃ x : ℕ, u*v=x^2 := by
  have he : g^2 * (u*v) = z^2 := by rw [← h]; ring
  have hd : g ∣ z := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    ⟨u*v, he.symm⟩
  obtain ⟨x,rfl⟩ := hd
  rw [mul_pow] at he
  exact ⟨x,Nat.eq_of_mul_eq_mul_left (by positivity) he⟩

lemma square_factor {a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a*b=z^2) : ∃ x : ℕ, a = Nat.gcd a b * x^2 := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ha' : g * (a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : g * (b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  obtain ⟨t,ht⟩ := unscale_square (u := a/g) (v := b/g) (z := z) hg (by rw [ha',hb',h])
  have hp : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hq : 0 < b/g := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  obtain ⟨x,hx⟩ := coprime_power hp hq (Nat.coprime_div_gcd_div_gcd hg) ht
  exact ⟨x,ha'.symm.trans (congrArg (g * ·) hx)⟩

lemma square_down {a b g z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : Nat.gcd a b = g) (h : a*b=z^2) : ∃ x : ℕ, a*g=x^2 := by
  obtain ⟨x,hx⟩ := square_factor ha hb h
  rw [hg] at hx
  exact ⟨g*x,by rw [hx]; ring⟩

lemma pow_between {x a b : ℕ} (ha : a^2 < x) (hb : x < (a+1)^2) (hx : x=b^2) :
    False := by
  rw [hx] at ha hb
  have := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp ha
  have := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp hb
  omega

end Sun

end

/-! ## 10. Reduction of the Lucas gcd by subtraction -/

section
/- The subtraction step for Lucas indices preserves the gcd. -/
namespace Sun

lemma OMul.le {d n : ℕ} (h : (∃ r : ℕ, n = d * (2*r+1))) : d ≤ n := by
  obtain ⟨t,rfl⟩ := h
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma OMul.add_two {d m k : ℕ} (hm : (∃ r : ℕ, m = d * (2*r+1))) (hk : (∃ r : ℕ, k = d * (2*r+1))) :
    (∃ r : ℕ, (k+2*m) = d * (2*r+1)) := by
  obtain ⟨r,rfl⟩ := hm
  obtain ⟨t,rfl⟩ := hk
  exact ⟨t+2*r+1,by ring⟩

lemma OMul.sub_two {d m k n : ℕ} (hm : (∃ r : ℕ, m = d * (2*r+1))) (hk : (∃ r : ℕ, k = d * (2*r+1)))
    (hd : 0 < d) (he : n+k=2*m) : (∃ r : ℕ, n = d * (2*r+1)) := by
  obtain ⟨r,rfl⟩ := hm
  obtain ⟨t,rfl⟩ := hk
  rw [show 2*(d*(2*r+1)) = d*(4*r+2) by ring] at he
  have hi : 2*t+1 ≤ 4*r+2 := Nat.le_of_mul_le_mul_left
    (show d*(2*t+1) ≤ d*(4*r+2) by omega) hd
  refine ⟨2*r-t,?_⟩
  suffices n + d*(2*t+1) = d*(2*(2*r-t)+1) + d*(2*t+1) from Nat.add_right_cancel this
  rw [he, ← Nat.mul_add, show 2*(2*r-t)+1+(2*t+1)=4*r+2 by omega]

lemma Spec.symm {m n : ℕ} (h : (Nat.gcd (lucas m) (lucas n) ∣ 2 ∨
    ∃ d : ℕ, 0 < d ∧ Nat.gcd (lucas m) (lucas n) = lucas d ∧ (∃ r : ℕ, m = d * (2*r+1)) ∧ (∃ r : ℕ, n = d * (2*r+1)))) : (Nat.gcd (lucas n) (lucas m) ∣ 2 ∨
    ∃ d : ℕ, 0 < d ∧ Nat.gcd (lucas n) (lucas m) = lucas d ∧ (∃ r : ℕ, n = d * (2*r+1)) ∧ (∃ r : ℕ, m = d * (2*r+1))) := by
  rw [Nat.gcd_comm]
  rcases h with h|⟨d,hd,hh,hm,hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨d,hd,hh,hn,hm⟩

lemma gcd_step {m n k t u : ℕ}
    (he : ∀ v : ℕ, (lucas n : ZMod v) + (-1)^t * (lucas k : ZMod v) = (lucas m : ZMod v) * lucas u) :
    Nat.gcd (lucas m) (lucas n) = Nat.gcd (lucas m) (lucas k) := by
  have hd (v : ℕ) (h : v ∣ lucas m) : v ∣ lucas n ↔ v ∣ lucas k := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    have hv := he v
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul] at hv
    rcases Nat.even_or_odd t with ht|ht
    · rw [ht.neg_one_pow, one_mul] at hv
      constructor <;> intro h0 <;> simpa [h0] using hv
    · rw [ht.neg_one_pow, neg_one_mul] at hv
      constructor <;> intro h0 <;> simpa [h0] using hv
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hd _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hd _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)))

theorem Lgcd (m n : ℕ) (hmn : m ≤ n) : (Nat.gcd (lucas m) (lucas n) ∣ 2 ∨
    ∃ d : ℕ, 0 < d ∧ Nat.gcd (lucas m) (lucas n) = lucas d ∧ (∃ r : ℕ, m = d * (2*r+1)) ∧ (∃ r : ℕ, n = d * (2*r+1))) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hm : m = 0
    · exact Or.inl (hm.symm ▸ (show Nat.gcd (lucas 0) (lucas n) ∣ 2 from Nat.gcd_dvd_left _ _))
    by_cases he : m = n
    · subst n
      exact Or.inr ⟨m,by omega,Nat.gcd_self _,⟨0,by ring⟩,⟨0,by ring⟩⟩
    have recur (k : ℕ) (hkn : k < n) : (Nat.gcd (lucas m) (lucas k) ∣ 2 ∨
    ∃ d : ℕ, 0 < d ∧ Nat.gcd (lucas m) (lucas k) = lucas d ∧ (∃ r : ℕ, m = d * (2*r+1)) ∧ (∃ r : ℕ, k = d * (2*r+1))) := by
      rcases Nat.le_total m k with h|h
      · exact ih k hkn m h
      · exact Spec.symm (ih m (by omega) k h)
    by_cases h : 2*m ≤ n
    · let k := n-2*m
      have eq : n = k+2*m := by dsimp [k]; omega
      have hg : Nat.gcd (lucas m) (lucas n) = Nat.gcd (lucas m) (lucas k) := by
        apply gcd_step (t := m) (u := k+m)
        intro v
        rw [eq, mul_comm (lucas m : ZMod v)]
        exact Lproduct k m
      rw [hg]
      rcases recur k (by omega) with h|⟨d,hd,hh,hm,hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨d,hd,hh,hm,eq.symm ▸ OMul.add_two hm hk⟩
    · let k := 2*m-n
      let t := n-m
      have eq : n+k=2*m := by dsimp [k]; omega
      have eq1 : n=k+2*t := by dsimp [t]; omega
      have eq2 : m=k+t := by dsimp [t]; omega
      have hg : Nat.gcd (lucas m) (lucas n) = Nat.gcd (lucas m) (lucas k) := by
        apply gcd_step (t := t) (u := t)
        intro v
        have hv := Lproduct (R := ZMod v) k t
        rwa [← eq1, ← eq2] at hv
      rw [hg]
      rcases recur k (by omega) with h|⟨d,hd,hh,hm,hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨d,hd,hh,hm,OMul.sub_two hm hk hd eq⟩

end Sun

end

/-! ## 11. Square products of Lucas numbers -/

section
namespace Sun

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Ldiv_odd {n d : ℕ} (h : (∃ r : ℕ, n = d * (2*r+1))) : lucas d ∣ lucas n := by
  obtain ⟨r,rfl⟩ := h
  have he := scale_of_L (p := lucas d) ((ZMod.natCast_eq_zero_iff (lucas d) (lucas d)).mpr (dvd_refl _))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [show d*(2*r+1)=2*d*r+d by ring, Scale.shiftL (Scale.mul he r) d,
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _), mul_zero]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lthree_not {n : ℕ} (h : Odd n) : ¬ 3 ∣ lucas n := by
  intro hd
  have e := Nat.mod_eq_zero_of_dvd hd
  rw [Lmod3] at e
  rw [Nat.odd_iff] at h
  have : n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 := by omega
  rcases this with h0|h0|h0|h0 <;> rw [h0] at e <;> norm_num [lucas] at e

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Ltriple_odd {n : ℕ} (h : Odd n) : lucas (3*n) = lucas n * (lucas n^2+3) := by
  have he := Ltriple (R := ℤ) n
  rw [h.neg_one_pow, mul_neg_one, sub_neg_eq_add] at he
  exact_mod_cast he

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lcoprime {n : ℕ} (hn : Odd n) : Nat.Coprime (lucas n^2+3) (lucas n) := by
  rw [sq, Nat.coprime_mul_left_add_left, Nat.coprime_comm]
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr (Lthree_not hn)).symm

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lodd_table : ∀ i j : Fin 24,
    i.val % 2 = 1 → j.val % 2 = 1 → i.val % 4 ≠ j.val % 4 →
    ∀ t : Fin 16, lucas i.val % 16 = (lucas j.val % 16 * (t.val ^ 2 % 16)) % 16 →
    i.val % 3 = 0 ∧ j.val % 3 ≠ 0 := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lodd_mixed {n d x : ℕ} (hn : Odd n) (hd : Odd d) (h4 : n%4 ≠ d%4)
    (hx : lucas n = lucas d * x^2) : 3 ∣ n ∧ ¬3 ∣ d := by
  have h1 := Nat.odd_iff.mp hn
  have h2 := Nat.odd_iff.mp hd
  have he := congrArg (· % 16) hx
  change lucas n % 16 = (lucas d * x^2) % 16 at he
  rw [Nat.mul_mod, Nat.pow_mod, Lmod16 n, Lmod16 d] at he
  have hv := Lodd_table ⟨n%24,by omega⟩ ⟨d%24,by omega⟩ (by simp; omega) (by simp; omega)
    (by simp; omega) ⟨x%16,by omega⟩ he
  change n%24%3 = 0 ∧ d%24%3 ≠ 0 at hv
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lodd_class {n d r x : ℕ} (hn : 3 < n) (hd : d < n)
    (he : n = d*(2*r+1)) (hx : lucas n = lucas d * x^2) : False := by
  have hp : lucas n * lucas d = (lucas d*x)^2 := by rw [hx]; ring
  obtain ⟨hd',hr⟩ := Lodd_exclude hd he hp
  have hn' : Odd n := he.symm ▸ hd'.mul (show Odd (2*r+1) from ⟨r,rfl⟩)
  have h4 : n%4 ≠ d%4 := by
    have hr' : (2*r+1)%4=3 := by rw [Nat.odd_iff] at hr; omega
    rw [he, Nat.mul_mod, hr']
    rw [Nat.odd_iff] at hd'
    omega
  obtain ⟨hn3,hd3⟩ := Lodd_mixed hn' hd' h4 hx
  rw [he] at hn3
  obtain ⟨v,hv⟩ := (Nat.prime_three.dvd_mul.mp hn3).resolve_left hd3
  have hvo : Odd v := by rw [Nat.odd_iff]; omega
  let u := d*v
  have hu : Odd u := hd'.mul hvo
  have he' : n = 3*u := by rw [he,hv]; dsimp [u]; ring
  have hld : lucas d ∣ lucas u := by
    obtain ⟨t,ht⟩ := hvo
    exact Ldiv_odd ⟨t,by dsimp [u]; rw [ht]⟩
  have hc := Lcoprime hu
  have hcp := hc.mul_right (hc.of_dvd_right hld)
  rw [he', Ltriple_odd hu] at hp
  have hh : (lucas u^2+3)*(lucas u*lucas d) = (lucas d*x)^2 := by rw [← hp]; ring
  obtain ⟨y,hy⟩ := coprime_power (by omega) (Nat.mul_pos (Lpos u) (Lpos d)) hcp hh
  have hg := Lgt u (by omega)
  exact pow_between (a := lucas u) (by omega) (by nlinarith) hy

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lsquare_class {n x : ℕ} (hn : 3 < n) (hx : lucas n = x^2) : False := by
  rcases Nat.even_or_odd' n with ⟨r,hr|hr⟩
  · have he := Ldouble (R := ℤ) r
    rw [← hr, hx] at he
    have hgt := Lgt r (by omega)
    have ht : (3:ℤ) ≤ lucas r := by exact_mod_cast hgt
    push_cast at he
    rcases Nat.even_or_odd r with h|h
    · rw [h.neg_one_pow] at he
      by_cases hj : (x:ℤ) < lucas r
      · have hl : (x:ℤ) ≤ lucas r - 1 := by omega
        nlinarith [Nat.cast_nonneg (α := ℤ) x]
      · nlinarith
    · rw [h.neg_one_pow] at he
      by_cases hj : (lucas r:ℤ) < x
      · have hl : (lucas r:ℤ) + 1 ≤ x := by omega
        nlinarith
      · nlinarith [Nat.cast_nonneg (α := ℤ) x]
  · exact Lodd_class (d := 1) (r := r) (x := x) hn (by omega) (by omega)
      (by rw [lucas,one_mul];exact hx)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Ltwice_class {n x : ℕ} (hn : 6 < n) (hx : lucas n = 2*x^2) : False := by
  have ht : n%12 = 6 ∨ n%12 = 0 := by
    have he : lucas n % 8 = 2 * ((x%8)^2 % 8) % 8 := by
      rw [hx, Nat.mul_mod, Nat.pow_mod]
    rw [Lmod8] at he
    have hh : ∀ t : Fin 12, ∀ z : Fin 8, lucas t.val % 8 = 2 * (z.val^2 % 8) % 8 →
        t.val = 6 ∨ t.val = 0 := by decide +kernel
    exact hh ⟨n%12,by omega⟩ ⟨x%8,by omega⟩ he
  rcases ht with h|h
  · have hs : lucas n * lucas 6 = (6*x)^2 := by rw [hx,show lucas 6 = 18 by rfl]; ring
    have he : n = 6*(2*(n/12)+1) := by omega
    have ho := (Lodd_exclude hn he hs).1
    exact (by decide : ¬ Odd (6:ℕ)) ho
  · exact Lzero_exclude (x := 2*x) (by omega : 0 < n) (by omega) (by rw [hx]; ring)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Lsmall_gcd {n a x : ℕ} (hn : 6 < n) (ha : 0 < a) (hd : Nat.gcd (lucas n) a ∣ 2)
    (hx : lucas n * a = x^2) : False := by
  obtain ⟨y,hy⟩ := square_factor (Lpos n) ha hx
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · rw [h,one_mul] at hy
    exact Lsquare_class (by omega) hy
  · rw [h] at hy
    exact Ltwice_class hn hy

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem no_lucas_square {m n x : ℕ} (hmn : m < n) (hn : 6 < n)
    (hx : lucas m * lucas n = x^2) : False := by
  rw [Nat.mul_comm] at hx
  rcases Spec.symm (Lgcd m n hmn.le) with h|⟨d,hd,hg,⟨r,hr⟩,hm⟩
  · exact Lsmall_gcd hn (Lpos m) h hx
  · obtain ⟨y,hy⟩ := square_factor (Lpos n) (Lpos m) hx
    rw [hg] at hy
    exact Lodd_class (by omega) (lt_of_le_of_lt (OMul.le hm) hmn) hr hy

end Sun

end

/-! ## 12. Square products of Fibonacci numbers -/

section
namespace Sun
open Nat (fib)

lemma Feven_class {d t y : ℕ} (hd : 0 < d) (ht : 6 < t) (hdt : d ∣ t)
    (h : fib (2*t) = fib d * y^2) : False := by
  obtain ⟨v,hv⟩ := Nat.isDvdSequence_fib d t hdt
  have hvp : 0 < v := by
    have htp := Nat.fib_pos.mpr (by omega : 0 < t)
    by_contra! h0
    rw [hv,show v=0 by omega,mul_zero] at htp
    omega
  rw [fib_twice, hv, Nat.mul_assoc] at h
  have he := Nat.eq_of_mul_eq_mul_left (Nat.fib_pos.mpr hd) h
  rw [mul_comm] at he
  have gg : Nat.gcd (lucas t) v ∣ 2 := by
    apply dvd_trans _ (FgcdL t)
    rw [hv]
    exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left v _)) (Nat.gcd_dvd_left _ _)
  exact Lsmall_gcd ht hvp gg he

theorem no_fib_square {m n x : ℕ} (hm : 0 < m) (hmn : m < n) (hn : 12 < n)
    (hx : fib m * fib n = x^2) : False := by
  rw [mul_comm] at hx
  obtain ⟨y,hy⟩ := square_factor (Nat.fib_pos.mpr (hm.trans hmn)) (Nat.fib_pos.mpr hm) hx
  rw [← Nat.fib_gcd] at hy
  let d := Nat.gcd n m
  have hd : 0 < d := Nat.gcd_pos_of_pos_right n hm
  have hdn : d < n := lt_of_le_of_lt (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hmn
  obtain ⟨k,hk⟩ : d ∣ n := Nat.gcd_dvd_left _ _
  change fib n = fib d * y^2 at hy
  rcases Nat.even_or_odd' k with ⟨t,ht|ht⟩
  · have he : n = 2*(d*t) := by rw [hk,ht]; ring
    rw [he] at hy
    exact Feven_class hd (by omega) (dvd_mul_right d t) hy
  · have he : n = d*(2*t+1) := by rw [hk,ht]
    exact Fodd_exclude hdn he (x := fib d * y) (by rw [hy]; ring)

end Sun

end

/-! ## Valuations at a prime shared by two terms

For p dividing F_n the fib addition law gives
  F_(kn) = F_n c_k,  c_k F_(n+1) ≡ k F_(n+1)^k mod p.
An odd prime dividing L_n cannot divide F_n, so we apply this twice
at indices 2m and 2n. No p-adic extension field is needed here. -/
namespace Sun
open Nat (fib)

lemma fib_cofactor {n p : ℕ} (hn : 0 < n) (hp : p ∣ fib n) (k : ℕ) :
    ∃ c : ℕ, fib (n*k) = fib n * c ∧
      (c : ZMod p) * fib (n+1) = k * (fib (n+1) : ZMod p)^k ∧
      (fib (n*k+1) : ZMod p) = (fib (n+1) : ZMod p)^k := by
  have hp0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨c,hc,he,hu⟩ := ih
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have ht : (fib s : ZMod p) = fib (s.succ+1) := by
      rw [show s.succ+1 = s+2 from rfl,Nat.fib_add_two,Nat.cast_add,hp0,add_zero]
    refine ⟨c * fib s + fib (s.succ*k+1), ?_,?_,?_⟩
    · rw [Nat.mul_succ, Nat.add_succ, Nat.fib_add, hc]
      ring
    · push_cast
      rw [ht,hu,pow_succ]
      linear_combination (fib (s.succ+1) : ZMod p) * he
    · rw [Nat.mul_succ, Nat.fib_add]
      push_cast
      rw [hp0,hu,pow_succ]
      ring

lemma fib_val_mul {n k p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p ∣ fib n) (hk : ¬ p ∣ k) :
    padicValNat p (fib (n*k)) = padicValNat p (fib n) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc,he,_⟩ := fib_cofactor hn hd k
  have ha : (fib (n+1) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have h' := Nat.dvd_gcd hd h
    rw [(Nat.fib_coprime_fib_succ n).gcd_eq_one] at h'
    exact hp.not_dvd_one h'
  have hk' : (k : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hpc : ¬p ∣ c := by
    intro h
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul] at he
    exact (mul_ne_zero hk' (pow_ne_zero k ha)) he.symm
  have hc0 : c ≠ 0 := fun h => hpc (h.symm ▸ dvd_zero _)
  rw [hc,padicValNat.mul (Nat.fib_pos.mpr hn).ne' hc0,
      padicValNat.eq_zero_of_not_dvd hpc,Nat.add_zero]

lemma joint_fib {m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : p.Prime)
    (hpm : ¬ p ∣ m) (hpn : ¬ p ∣ n) (hM : p ∣ fib m) (hN : p ∣ fib n) :
    padicValNat p (fib m) = padicValNat p (fib n) := by
  rw [← fib_val_mul hm hp hM hpn, ← fib_val_mul hn hp hN hpm, Nat.mul_comm m n]

lemma val_double {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (h2 : ¬p ∣ 2) (h : p ∣ lucas n) :
    padicValNat p (fib (2*n)) = padicValNat p (lucas n) := by
  have : Fact p.Prime := ⟨hp⟩
  have h' : ¬p ∣ fib n := fun a => h2 (dvd_trans (Nat.dvd_gcd a h) (FgcdL n))
  rw [fib_twice,padicValNat.mul (Nat.fib_pos.mpr hn).ne' (Lpos n).ne',
      padicValNat.eq_zero_of_not_dvd h',Nat.zero_add]

lemma joint_lucas {m n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h2 : ¬p ∣ 2)
    (hpm : ¬ p ∣ max m 1) (hpn : ¬ p ∣ n) (hM : p ∣ lucas m) (hN : p ∣ lucas n) :
    padicValNat p (lucas m) = padicValNat p (lucas n) := by
  have hm : 0 < m := by
    by_contra! h
    rw [show m=0 by omega] at hM
    exact h2 hM
  rw [Nat.max_eq_left hm] at hpm
  rw [← val_double hm hp h2 hM, ← val_double hn hp h2 hN]
  apply joint_fib (by omega) (by omega) hp
  · exact fun h => (hp.dvd_mul.mp h).elim h2 hpm
  · exact fun h => (hp.dvd_mul.mp h).elim h2 hpn
  · rw [fib_twice]
    exact dvd_mul_of_dvd_right hM _
  · rw [fib_twice]
    exact dvd_mul_of_dvd_right hN _

lemma no_odd_power {x y b q p : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime)
    (h1 : 0 < padicValNat p y) (h2 : padicValNat p y ≤ 2)
    (hj : p ∣ x → padicValNat p x = padicValNat p y)
    (he : x*y=b^q) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h : q ∣ padicValNat p x + padicValNat p y := by
    rw [← padicValNat.mul hx.ne' hy.ne', he,padicValNat.pow]
    exact dvd_mul_right _ _
  have hd : q ∣ padicValNat p y := by
    by_cases hpx : p ∣ x
    · rw [hj hpx, ← two_mul] at h
      exact (hq.dvd_mul.mp h).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · rwa [padicValNat.eq_zero_of_not_dvd hpx, zero_add] at h
  have := Nat.le_of_dvd h1 hd
  omega
end Sun

/-- For each individual term past the cutoff, the primes at least 7
with multiplicity one or two cannot all divide any positive t ≤ n². -/
def H1 : Prop :=
  ∀ n : ℕ, 1100 ≤ n → ∀ x : ℕ, x = Nat.fib n ∨ x = lucas n →
    ∀ t : ℕ, 0 < t → t ≤ n^2 →
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ t ∧
        0 < padicValNat p x ∧ padicValNat p x ≤ 2

/-- The bounded calculation, stated for prime exponents. -/
def H2 : Prop :=
  (∀ m n b q : ℕ, 2 < m → m < n → n ≤ 1100 → q.Prime →
    Nat.fib m * Nat.fib n = b^q → Nat.fib m * Nat.fib n = 2^4) ∧
  (∀ m n b q : ℕ, m < n → n ≤ 1100 → q.Prime →
    lucas m * lucas n = b^q →
    lucas m * lucas n = 2^3 ∨ lucas m * lucas n = 6^2 ∨ lucas m * lucas n = 2^2)

open Sun

lemma witness {m n x : ℕ} (h : H1) (hmn : m < n) (hn : 1100 ≤ n)
    (hx : x = fib n ∨ x = lucas n) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ 2 ∧ ¬p ∣ max m 1 ∧ ¬p ∣ n ∧
      0 < padicValNat p x ∧ padicValNat p x ≤ 2 := by
  obtain ⟨p,hp,h7,ht,ha,hb⟩ := h n hn x hx (max m 1 * n)
    (Nat.mul_pos (by omega) (by omega)) (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  refine ⟨p,hp,Nat.not_dvd_of_pos_of_lt (by decide) (by omega),?_,?_,ha,hb⟩
  · exact fun hd => ht (dvd_mul_of_dvd_left hd _)
  · exact fun hd => ht (dvd_mul_of_dvd_right hd _)

lemma classify_fib (h1 : H1) (h2 : H2) {m n b q : ℕ} (hm : 2 < m) (hmn : m < n)
    (hq : q.Prime) (he : fib m * fib n = b^q) : fib m * fib n = 2^4 := by
  by_cases hn : n ≤ 1100
  · exact h2.1 _ _ _ _ hm hmn hn hq he
  exfalso
  by_cases h : q=2
  · subst q
    exact no_fib_square (by omega) hmn (by omega) he
  obtain ⟨p,hp,_,hpm,hpn,ha,hb⟩ := witness h1 hmn (by omega) (Or.inl rfl)
  rw [Nat.max_eq_left (by omega : 1 ≤ m)] at hpm
  have hd : p ∣ fib n := by
    by_contra hnd
    rw [padicValNat.eq_zero_of_not_dvd hnd] at ha
    omega
  exact no_odd_power (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega)) hq
    (by have := hq.two_le; omega) hp ha hb
    (fun hm' => joint_fib (by omega) (by omega) hp hpm hpn hm' hd) he

lemma classify_lucas (h1 : H1) (h2 : H2) {m n b q : ℕ} (hmn : m < n)
    (hq : q.Prime) (he : lucas m * lucas n = b^q) :
    lucas m * lucas n = 2^3 ∨ lucas m * lucas n = 6^2 ∨ lucas m * lucas n = 2^2 := by
  by_cases hn : n ≤ 1100
  · exact h2.2 _ _ _ _ hmn hn hq he
  exfalso
  by_cases h : q=2
  · subst q
    exact no_lucas_square hmn (by omega) he
  obtain ⟨p,hp,hp2,hpm,hpn,ha,hb⟩ := witness h1 hmn (by omega) (Or.inr rfl)
  have hd : p ∣ lucas n := by
    by_contra hnd
    rw [padicValNat.eq_zero_of_not_dvd hnd] at ha
    omega
  exact no_odd_power (Lpos m) (Lpos n) hq (by have := hq.two_le; omega) hp ha hb
    (fun hm' => joint_lucas (by omega) hp hp2 hpm hpn hm' hd) he

lemma prime_exponent {x : ℕ} (hx : IsPerfectPower x) :
    ∃ b q : ℕ, q.Prime ∧ x=b^q := by
  obtain ⟨k,e,_,he,hk⟩ := hx
  obtain ⟨q,hq,t,ht⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  exact ⟨k^t,q,hq,by rw [hk,ht,Nat.mul_comm q t,pow_mul]⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_485037.main := by
  intro h1 h2
  constructor
  · ext x
    constructor
    · rintro ⟨hx,m,n,hm,hmn,rfl⟩
      obtain ⟨b,q,hq,h⟩ := prime_exponent hx
      exact classify_fib h1 h2 hm hmn hq h
    · intro hx
      change x = 2^4 at hx
      subst x
      exact ⟨⟨2,4,by decide,by decide,rfl⟩,3,6,by decide,by decide,by decide⟩
  · ext x
    constructor
    · rintro ⟨hx,m,n,hmn,rfl⟩
      obtain ⟨b,q,hq,h⟩ := prime_exponent hx
      exact classify_lucas h1 h2 hmn hq h
    · intro hx
      change x = 2^3 ∨ x = 6^2 ∨ x = 2^2 at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨⟨2,3,by decide,by decide,rfl⟩,0,3,by decide,by decide⟩
      · exact ⟨⟨6,2,by decide,by decide,rfl⟩,0,6,by decide,by decide⟩
      · exact ⟨⟨2,2,by decide,by decide,rfl⟩,1,3,by decide,by decide⟩

end OMA.R_mo_485037_R2

/-! ## 1. A spectral upper bound for traces of quadratic units -/

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace LucasSpectral

set_option maxHeartbeats 900000 in
def loss (p : Nat.Primes) : ℝ :=
  (if p.val = 2 then 1 else 0) + (if p.val = 5 then 1/2 else 0)

set_option maxHeartbeats 900000 in
def penalty (p : Nat.Primes) : ℝ :=
  loss p + (if p.val = 3 then 1/2 else 0)

set_option maxHeartbeats 900000 in
def credit (b : Bool) : ℝ := if b then 0.54 else 0.24

set_option maxHeartbeats 900000 in
lemma penalty_sum : HasPrimeSum penalty
    (1 * log 2 + 1/2 * log 5 + 1/2 * log 3) := by
  have h2 := HasPrimeSum.single (show Nat.Prime 2 by decide) 1
  have h5 := HasPrimeSum.single (show Nat.Prime 5 by decide) (1/2)
  have h3 := HasPrimeSum.single (show Nat.Prime 3 by decide) (1/2)
  have hh := (h2.add h5).add h3
  norm_num only [Nat.cast_ofNat] at hh
  apply hh.congr
  intro p
  simp [penalty, loss]

set_option maxHeartbeats 900000 in
lemma two_scores (b : Bool) :
    credit b ≤ Shape.score 4 (Shape.hex.weightLog b) 1 (2/3) := by
  cases b <;> simp only [credit, Shape.score, Shape.weightLog] <;> norm_num <;> beal_num

set_option maxHeartbeats 900000 in
lemma use_active {p : Nat.Primes} (hp : 7 ≤ p.val) {m : ℝ} (hm : 3 ≤ m)
    (b : Bool) {x : PadicAlgCl p.val}
    (hx : JBound (x - Shape.ε b) m (m - 1)) :
    Shape.hex.Local p 4 x (m * credit b) := by
  have hp3 : p.val ≠ 3 := by omega
  apply Shape.Local.scaled b m (2/3) (credit b) hx
  · simp [Shape.vd, Shape.wild, Shape.n, hp3]
    linarith
  · linarith
  · norm_num
  · norm_num
  · cases b <;> simp [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, hp3]
  · cases b <;> simp [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, hp3] <;> linarith
  · exact two_scores b
  · cases b <;> simp [Shape.vf, Shape.vd, Shape.wild, Shape.n, hp3]

set_option maxHeartbeats 900000 in
lemma use_inactive {p : Nat.Primes} {x : PadicAlgCl p.val}
    (hx : JExact x 0 (-loss p)) : Shape.hex.Local p 4 x (-penalty p) := by
  apply Shape.Local.inactive (m := 0) (D := loss p) (by simpa using hx)
  · unfold loss
    split_ifs <;> norm_num
  · simp only [penalty, loss, Shape.vd, Shape.wild, Shape.n, abs_zero]
    by_cases hp : p.val = 3
    · simp [hp]
      norm_num
    · simp [hp]
      split_ifs <;> norm_num

set_option maxHeartbeats 900000 in
def Test (p : Nat.Primes) (m : ℝ) (x : Bool → PadicAlgCl p.val) : Prop :=
  (m = 0 ∧ ∀ i, JExact (x i) 0 (-loss p)) ∨
  (7 ≤ p.val ∧ 3 ≤ m ∧ ∃ b : Bool,
    JBound (x true - Shape.ε b) m (m - 1) ∧
    JBound (x false - Shape.ε (!b)) m (m - 1))

set_option maxHeartbeats 900000 in
lemma use_test {p : Nat.Primes} {m : ℝ} {x : Bool → PadicAlgCl p.val}
    (hx : Test p m x) :
    ∃ d : Bool → ℝ, (∀ i, Shape.hex.Local p 4 (x i) (d i)) ∧
      2 * (0.39 * m - penalty p) ≤ ∑ i, d i := by
  rcases hx with ⟨rfl,h⟩ | ⟨hp,hm,b,h1,h2⟩
  · refine ⟨fun _ => -penalty p, fun i => use_inactive (h i), ?_⟩
    rw [Fintype.sum_bool]
    linarith
  · refine ⟨fun i => if i then m * credit b else m * credit (!b), ?_, ?_⟩
    · intro i
      cases i
      · exact use_active hp hm (!b) h2
      · exact use_active hp hm b h1
    · have hpen : penalty p = 0 := by
        simp [penalty, loss, show p.val ≠ 2 by omega, show p.val ≠ 3 by omega,
              show p.val ≠ 5 by omega]
      rw [Fintype.sum_bool, hpen]
      cases b <;> norm_num [credit] <;> linarith

set_option maxHeartbeats 900000 in
lemma numerical :
    log 2 + Shape.hex.delta + max 0 (log (3*4/2) + budget 4)
      + (1 * log 2 + 1/2 * log 5 + 1/2 * log 3) ≤ 6 := by
  simp only [Shape.delta, Shape.e, budget]
  beal_num

set_option maxHeartbeats 900000 in
theorem comparison : Global Shape.Local :=
  global_of_spectral @Spectral.inequality Cyclic.localBridge

set_option maxHeartbeats 900000 in
/-- At an active prime one p-adic jet bound on the square suffices for both flags. -/
lemma active_of_square {p : Nat.Primes} (hp : 7 ≤ p.val) {m : ℝ} (hm : 3 ≤ m)
    {z : PadicAlgCl p.val} (hj : JExact (z^2 - 1) m (m - 1)) :
    Test p m (fun i => if i then z else -z) := by
  have ht : VExact p.val (2 : PadicAlgCl p.val) 0 := by
    simpa [show p.val ≠ 2 by omega] using (VExact.two (p := p.val))
  right
  refine ⟨hp, hm, ?_⟩
  rcases hj.peel_sq_one ht (by linarith) (by linarith) with ⟨hz,_⟩|⟨hz,_⟩
  · refine ⟨true, ?_, ?_⟩
    · simpa [Shape.ε] using hz.bound
    · simpa [Shape.ε, sub_eq_add_neg, add_comm] using hz.bound.neg
  · refine ⟨false, ?_, ?_⟩
    · simpa [Shape.ε] using hz.bound
    · simpa [Shape.ε, sub_eq_add_neg, add_comm] using hz.bound.neg

set_option maxHeartbeats 900000 in
/-- The two signed estimates give an upper bound on the weighted prime sum. -/
theorem upper {h M : ℝ} {E : Nat.Primes → ℝ} (hE : HasPrimeSum E M)
    (w : Qbar) (R : Finset Qbar) (a b : Bool → Qbar)
    (hw : Shape.hex.Root w) (hs : inverseStable w R)
    (hR : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1)
    (hmem : ∀ i, a i / b i ∈ R) (hcard : R.card ≤ 4)
    (hlarge : 9 ≤ h/3 + log 2)
    (harch : ∀ i (σ : Qbar →+* ℂ),
        log (‖σ (a i)‖ ^ ((2:ℝ)/3) + ‖σ (b i)‖ ^ ((2:ℝ)/3)) ≤ h/3 + log 2)
    (hu : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) (i : Bool),
        Shape.hex.padMin (σ (a i)) (σ (b i)) = 0)
    (htest : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
        Test p (E p) (fun i => σ (a i) / σ (b i))) :
    0.39 * M ≤ h / 3 + 6 := by
  have hg := (hE.const_mul 0.39).sub penalty_sum
  have hsum : primeSum (fun p => 0.39 * E p - penalty p) ≤ h/3 + log 2 +
      Shape.hex.delta + max 0 (log ((Shape.hex.n : ℝ) * R.card / 2) + budget 4) := by
    apply comparison Shape.hex w R a b 4 _ _ (fun _ => 0) hw hs hR hmem
      (by norm_num) hg.fin HasPrimeSum.zero.fin
    · simpa only [Shape.n, Nat.cast_ofNat] using harch
    · intro p σ
      obtain ⟨d,hd,hh⟩ := use_test (htest p σ)
      refine ⟨d, fun i => ⟨hd i, (hu p σ i).le⟩, ?_⟩
      simpa [hu] using hh
    · rw [HasPrimeSum.zero.eq, add_zero]
      exact hlarge
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨_, hmem true⟩
  have hc : (R.card : ℝ) ≤ 4 := by exact_mod_cast hcard
  have hl : log (3 * (R.card : ℝ) / 2) ≤ log (3 * 4 / 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hm := max_le_max (le_refl (0 : ℝ)) (add_le_add_left hl (budget 4))
  rw [hg.eq] at hsum
  norm_num only [Shape.n, Nat.cast_ofNat] at hsum
  linarith [numerical]

set_option maxHeartbeats 900000 in
def ram (p : Nat.Primes) : ℝ := if p.val = 5 then 1/2 else 0

set_option maxHeartbeats 900000 in
lemma unit_of_quadratic {p : Nat.Primes} {x : PadicAlgCl p.val}
    (hx : x^2 = x+1) : VExact p.val x 0 := by
  have hn : x ≠ 0 := by intro e; simp [e] at hx
  obtain ⟨k,hk⟩ := VExact.exists (p := p.val) hn
  by_cases h : k = 0
  · rwa [h] at hk
  have hs := hk.pow 2
  rw [hx] at hs
  have he := hs.unique (hk.add_of_ne VExact.one h)
  norm_num at he
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [min_eq_left hl.le] at he
    linarith
  · rw [min_eq_right hl.le] at he
    linarith

set_option maxHeartbeats 900000 in
lemma jet_of_quadratic {p : Nat.Primes} {x : PadicAlgCl p.val}
    (hx : x^2 = x+1) : JExact x 0 (0 - ram p) := by
  have hu := unit_of_quadratic hx
  have hdisc : (2*x-1)^2 = (5 : PadicAlgCl p.val) := by linear_combination 4 * hx
  have hv : VExact p.val (2*x-1) (ram p) := by
    have ht : VExact p.val ((2*x-1)^2) (if p.val=5 then 1 else 0) := by
      rw [hdisc]
      simpa only [Nat.cast_ofNat] using
        (VExact.prime (p := p.val) (show Nat.Prime 5 by decide))
    have hs := ht.of_pow (by decide)
    by_cases hp : p.val = 5 <;> simpa [ram, hp] using hs
  refine ⟨hu, fun j => ?_⟩
  have ht := j.proxy hu.bound
  have hq := ht.pow 2
  simp only [mul_zero] at hq
  have he := (hq.sub (ht.add Jet.Proxy.one)).err
  rw [hx, sub_self, j.D_zero, zero_sub] at he
  apply hv.coe.cancel_left
  rw [add_sub_cancel]
  apply he.neg.congr
  simp only [PadicComplex.coe_eq, map_sub, map_mul, map_ofNat, map_one, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  ring

set_option maxHeartbeats 900000 in
/-- The local test follows from the quadratic unit and Lucas identities. -/
lemma local_from_identities {p : Nat.Primes} {m : ℝ} {n L : ℕ}
    {α β z : PadicAlgCl p.val} (ha : α^2 = α+1) (hb : β^2 = β+1)
    (hz : z^2 = -(α^n) / β^n) (hL : (L : PadicAlgCl p.val) = α^n + β^n)
    (hn : L ≠ 0)
    (he : m = 0 ∨ (7 ≤ p.val ∧ 3 ≤ m ∧ m = padicValNat p.val L)) :
    Test p m (fun i => if i then z else -z) := by
  have hβ := (jet_of_quadratic hb).pow_loss n
  simp only [mul_zero] at hβ
  rcases he with rfl | ⟨hp,hm,hv⟩
  · have hα := (jet_of_quadratic ha).pow_loss n
    simp only [mul_zero] at hα
    have he := hα.neg.div_loss hβ
    rw [← hz, sub_zero] at he
    have htwo : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) (if p.val=2 then 1 else 0) :=
      VExact.prime (by decide)
    have hj : JExact z 0 (-loss p) := by
      have h := he.of_pow htwo
      simp only [zero_div] at h
      apply h.mono
      unfold loss ram
      ring_nf
      exact le_rfl
    left
    refine ⟨rfl, fun i => ?_⟩
    cases i
    · exact hj.neg
    · exact hj
  · have hj := JExact.natCast (p := p.val) hn
    rw [← hv] at hj
    have hr : ram p = 0 := by simp [ram, show p.val ≠ 5 by omega]
    rw [hr] at hβ
    have he := hj.neg.div_loss (hβ.mono (show (0:ℝ)-1 ≤ 0-0 by norm_num))
    have eq : -(L : PadicAlgCl p.val) / β^n = z^2 - 1 := by
      rw [hL, hz, ← div_self hβ.val.ne] -- rewrite only the final unit
      ring
    rw [eq, sub_zero] at he
    exact active_of_square hp hm he
set_option maxHeartbeats 900000 in
def signed (a : Qbar) (i : Bool) : Qbar := if i then a else -a

set_option maxHeartbeats 900000 in
/-- No p-adic hypotheses are needed once the quadratic units are specified. -/
theorem lucas_estimate {n L : ℕ} (hn : L ≠ 0)
    {h M : ℝ} {E : Nat.Primes → ℝ} (hE : HasPrimeSum E M)
    (hcut : ∀ p : Nat.Primes, E p = 0 ∨
      (7 ≤ p.val ∧ 3 ≤ E p ∧ E p = padicValNat p.val L))
    (α β a b : Qbar)
    (ha : α^2 = α+1) (hb : β^2 = β+1)
    (hL : (L : Qbar) = α^n + β^n)
    (hA : a^2 = α^n) (hB : b^2 = -(β^n))
    (w : Qbar) (R : Finset Qbar)
    (hw : Shape.hex.Root w) (hs : inverseStable w R)
    (hR : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1)
    (hmem : ∀ i, signed a i / b ∈ R) (hcard : R.card ≤ 4)
    (hlarge : 9 ≤ h/3 + log 2)
    (harch : ∀ σ : Qbar →+* ℂ,
        log (‖σ a‖ ^ ((2:ℝ)/3) + ‖σ b‖ ^ ((2:ℝ)/3)) ≤ h/3 + log 2) :
    0.39 * M ≤ h / 3 + 6 := by
  apply upper hE w R (signed a) (fun _ => b) hw hs hR hmem hcard hlarge
  · intro i σ
    cases i <;> simpa [signed] using harch σ
  · intro p σ i
    have ha' : σ α ^ 2 = σ α + 1 := by simpa using congrArg σ ha
    have hb' : σ β ^ 2 = σ β + 1 := by simpa using congrArg σ hb
    have hu : VExact p.val ((σ a)^2) 0 := by
      rw [← map_pow, hA, map_pow]
      simpa only [mul_zero] using (unit_of_quadratic ha').pow n
    have hv : VExact p.val ((σ b)^2) 0 := by
      rw [← map_pow, hB, map_neg, map_pow]
      simpa only [mul_zero] using ((unit_of_quadratic hb').pow n).neg
    have h1 : VExact p.val (σ (signed a i)) 0 := by
      have hu' : VExact p.val (σ a) 0 := by simpa using hu.of_pow (by decide)
      cases i
      · simpa [signed] using hu'.neg
      · exact hu'
    have h2 : VExact p.val (σ b) 0 := by simpa using hv.of_pow (by decide)
    simp [Shape.padMin, padVal, h1.log_eq, h2.log_eq]
  · intro p σ
    have ha' : σ α ^ 2 = σ α + 1 := by simpa using congrArg σ ha
    have hb' : σ β ^ 2 = σ β + 1 := by simpa using congrArg σ hb
    have hL' : (L : PadicAlgCl p.val) = σ α ^ n + σ β ^ n :=
      by simpa using congrArg σ hL
    have hz : (σ a / σ b)^2 = -(σ α ^ n) / σ β ^ n := by
      rw [div_pow, ← map_pow, ← map_pow, hA, hB, map_neg, map_pow, map_pow,
        div_neg_eq_neg_div, neg_div]
    have ht := local_from_identities ha' hb' hz hL' hn (hcut p)
    have heq : (fun i => σ (signed a i) / σ b) =
        (fun i : Bool => if i then σ a / σ b else -(σ a / σ b)) := by
      funext i
      cases i <;> simp [signed, neg_div]
    rw [heq]
    exact ht

open scoped Classical in
set_option maxHeartbeats 900000 in
def orbit (z : Qbar) : Finset Qbar := {z, -z, z⁻¹, -z⁻¹}

set_option maxHeartbeats 900000 in
lemma in_orbit (x z : Qbar) :
    x ∈ orbit z ↔ x^2 = z^2 ∨ x^2 = (z⁻¹)^2 := by
  classical
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg, or_assoc]

set_option maxHeartbeats 900000 in
lemma orbit_size (z : Qbar) : (orbit z).card ≤ 4 := by
  classical
  unfold orbit
  exact (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp))))))

set_option maxHeartbeats 900000 in
lemma inv_mem {z t : Qbar} (ht : t ∈ orbit z) : t⁻¹ ∈ orbit z := by
  rw [in_orbit] at ht ⊢
  rcases ht with h|h
  · right; rw [inv_pow, h, inv_pow]
  · left; rw [inv_pow, h, inv_pow, inv_inv]

set_option maxHeartbeats 900000 in
lemma orbit_stable {z : Qbar} (w : Qbar)
    (hc : ∀ σ : Qbar →+* Qbar, σ z ∈ orbit z) : inverseStable w (orbit z) := by
  intro t ht σ
  have he : σ t ∈ orbit z := by
    classical
    have hz := hc σ
    have hneg (x : Qbar) (hx : x ∈ orbit z) : -x ∈ orbit z := by
      simpa only [in_orbit, neg_sq] using hx
    simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact hz
    · rw [map_neg]; exact hneg _ hz
    · rw [map_inv₀]; exact inv_mem hz
    · rw [map_neg, map_inv₀]; exact hneg _ (inv_mem hz)
  exact ⟨fun _ => he, fun _ => inv_mem he⟩

set_option maxHeartbeats 900000 in
lemma orbit_avoid {z : Qbar} (hz : z ≠ 0) (hz1 : z^2 ≠ 1)
    (t : Qbar) (ht : t ∈ orbit z) : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
  have hi : (z⁻¹)^2 ≠ 1 := by simpa [inv_pow] using hz1
  have aux (x : Qbar) (h : x ≠ 0) (h' : x^2 ≠ 1) :
      x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 :=
    ⟨h, fun he => h' (by rw [he]; norm_num), fun he => h' (by rw [he]; norm_num)⟩
  classical
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact aux _ hz hz1
  · exact aux _ (neg_ne_zero.mpr hz) (by rwa [neg_sq])
  · exact aux _ (inv_ne_zero hz) hi
  · exact aux _ (neg_ne_zero.mpr (inv_ne_zero hz)) (by rwa [neg_sq])

set_option maxHeartbeats 900000 in
lemma conjugate_ratio {n : ℕ} {α β z : Qbar}
    (ha : α^2 = α+1) (htr : α + β = 1)
    (hz : z^2 = -(α^n)/β^n) (σ : Qbar →+* Qbar) : σ z ∈ orbit z := by
  have h1 : σ α ^ 2 = σ α + 1 := by simpa using congrArg σ ha
  have ht : σ α + σ β = 1 := by simpa using congrArg σ htr
  have h2 : (σ α - α) * (σ α - β) = 0 := by
    linear_combination h1 - ha + (α - σ α)*htr
  have h3 : (σ z)^2 = -((σ α)^n)/(σ β)^n := by simpa using congrArg σ hz
  rw [in_orbit, h3]
  rcases mul_eq_zero.mp h2 with h|h
  · left
    have e := sub_eq_zero.mp h
    have e' : σ β = β := by rw [e] at ht; exact add_left_cancel (ht.trans htr.symm)
    rw [e, e', hz]
  · right
    have e := sub_eq_zero.mp h
    have e' : σ β = α := by
      rw [e] at ht
      exact add_left_cancel (ht.trans (htr.symm.trans (add_comm _ _)))
    rw [e, e', inv_pow, hz, inv_div, div_neg_eq_neg_div, neg_div]

set_option maxHeartbeats 900000 in
/-- Uniform archimedean estimate for the square roots. -/
lemma arch_bound (x y : ℂ) (H : ℝ) (hH : 1 ≤ H)
    (hd : ‖x^2 - y^2‖ = H) (hm : ‖x^2‖ * ‖y^2‖ = 1) :
    log (‖x‖ ^ ((2:ℝ)/3) + ‖y‖ ^ ((2:ℝ)/3)) ≤ log (2*H)/3 + log 2 := by
  have hp : 0 < H := by linarith
  have hxp : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro h
    simp [h] at hm
  have aux (u v : ℂ) (he : ‖u^2 - v^2‖ = H) (hf : ‖u^2‖ * ‖v^2‖ = 1) :
      ‖u‖ ^ ((2:ℝ)/3) ≤ (2*H) ^ ((1:ℝ)/3) := by
    have hb : ‖u^2‖ ≤ 2*H := by
      by_cases hv : ‖v^2‖ ≤ 1
      · have h1 := norm_sub_norm_le (u^2) (v^2)
        linarith
      · nlinarith [norm_nonneg (u^2)]
    rw [norm_pow] at hb
    calc
      ‖u‖ ^ ((2:ℝ)/3) = (‖u‖^2) ^ ((1:ℝ)/3) := by
        rw [← Real.rpow_natCast_mul (norm_nonneg u)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hb (by norm_num)
  have hx := aux x y hd hm
  have hy := aux y x (by rw [norm_sub_rev]; exact hd) (by rw [mul_comm]; exact hm)
  calc
    _ ≤ log (2 * (2*H)^((1:ℝ)/3)) := Real.log_le_log (by positivity) (by linarith)
    _ = _ := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity)]
      ring

set_option maxHeartbeats 900000 in
/-- Spectral estimate for an integer given by a Lucas trace. -/
theorem trace_bound {n L : ℕ} (hn : L ≠ 0)
    {M : ℝ} {E : Nat.Primes → ℝ} (hE : HasPrimeSum E M)
    (hcut : ∀ p : Nat.Primes, E p = 0 ∨
      (7 ≤ p.val ∧ 3 ≤ E p ∧ E p = padicValNat p.val L))
    (α β : Qbar) (ha : α^2 = α+1) (htr : α+β=1)
    (hL : (L : Qbar) = α^n + β^n)
    (hlarge : 9 ≤ log (2*L)/3 + log 2) :
    0.39 * M ≤ log (2*L) / 3 + 6 := by
  classical
  have hp : α * β = -1 := by linear_combination α*htr - ha
  have hb : β^2 = β+1 := by linear_combination ha + (β - α)*htr
  have hna : α ≠ 0 := by intro h; simp [h] at hp
  have hnb : β ≠ 0 := by intro h; simp [h] at hp
  obtain ⟨a,hA⟩ := IsAlgClosed.exists_pow_nat_eq (α^n) (show 0 < 2 by decide)
  obtain ⟨b,hB⟩ := IsAlgClosed.exists_pow_nat_eq (-(β^n)) (show 0 < 2 by decide)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : Qbar) (show 0 < 2 by decide)
  let w := (d-1)/2
  have hw : Shape.hex.Root w := by
    simp only [Shape.Root, Shape.e, Nat.cast_one, w]
    linear_combination hd/4
  let z := a/b
  have hz : z^2 = -(α^n)/β^n := by
    rw [show z = a/b by rfl, div_pow, hA, hB, div_neg_eq_neg_div, neg_div]
  have h0 : z ≠ 0 := by
    intro h
    have hh := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero n hna)) (pow_ne_zero n hnb)
    exact hh (by rw [← hz, h]; norm_num)
  have h1 : z^2 ≠ 1 := by
    intro h
    rw [hz] at h
    have he := (div_eq_one_iff_eq (pow_ne_zero n hnb)).mp h
    have hL0 : (L : Qbar) = 0 := by rw [hL, ← he, add_neg_cancel]
    exact hn (by exact_mod_cast hL0)
  apply lucas_estimate hn hE hcut α β a b ha hb hL hA hB w (orbit z) hw
    (orbit_stable w (conjugate_ratio ha htr hz)) (orbit_avoid h0 h1)
    _ (orbit_size z) hlarge
  · intro σ
    apply arch_bound _ _ _ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    · have he : (σ a)^2 - (σ b)^2 = (L : ℂ) := by
        rw [← map_pow, ← map_pow, hA, hB, map_neg, sub_neg_eq_add, ← map_add, ← hL,
          map_natCast]
      rw [he]
      simp
    · rw [← norm_mul, ← map_pow, ← map_pow, hA, hB, ← map_mul, mul_neg, ← mul_pow, hp,
        map_neg, map_pow, map_neg, map_one, norm_neg, norm_pow, norm_neg, norm_one, one_pow]
  · intro i
    cases i <;> simp [signed, orbit, z, neg_div]
set_option maxHeartbeats 900000 in
/-- Same recursion as in OMA.S_mo_485037. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n+1) + lucas n

set_option maxHeartbeats 900000 in
lemma lucas_trace (α β : Qbar) (ha : α^2 = α+1) (hb : β^2 = β+1)
    (htr : α+β=1) (n : ℕ) : (lucas n : Qbar) = α^n + β^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas, htr]
  | more n h0 h1 =>
    rw [lucas, Nat.cast_add, h1, h0, pow_add α n 2, pow_add β n 2, ha, hb]
    ring

set_option maxHeartbeats 900000 in
lemma lucas_lower (n : ℕ) : (3/2:ℝ)^n ≤ 2 * lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => norm_num [lucas]
  | more n h0 h1 =>
    rw [lucas, Nat.cast_add, pow_add]
    rw [pow_succ] at h1
    linarith [show (0:ℝ) ≤ (3/2:ℝ)^n by positivity]

set_option maxHeartbeats 900000 in
lemma log_lower (n : ℕ) :
    0.4 * n ≤ log (2 * lucas n) := by
  have h := Real.log_le_log (by positivity) (lucas_lower n)
  rw [Real.log_pow] at h
  have hr : (0.4:ℝ) ≤ log (3/2) := by beal_num
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

set_option maxHeartbeats 900000 in
theorem large_bound (n : ℕ) (hn : 1100 ≤ n)
    {M : ℝ} {E : Nat.Primes → ℝ} (hE : HasPrimeSum E M)
    (hcut : ∀ p : Nat.Primes, E p = 0 ∨
      (7 ≤ p.val ∧ 3 ≤ E p ∧ E p = padicValNat p.val (lucas n))) :
    M < log (2*lucas n) - log 24 - 5 * log n := by
  have hnR : (1100 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by linarith
  have hL : lucas n ≠ 0 := by
    have h := lucas_lower n
    intro e
    rw [e, Nat.cast_zero, mul_zero] at h
    exact (not_lt_of_ge h) (by positivity)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (5 : Qbar) (show 0 < 2 by decide)
  let α := (1+c)/2
  let β := (1-c)/2
  have ha : α^2 = α+1 := by dsimp [α]; linear_combination hc/4
  have hb : β^2 = β+1 := by dsimp [β]; linear_combination hc/4
  have ht : α+β=1 := by dsimp [α,β]; ring
  have hlog : 0 ≤ log 2 := by beal_num
  have hu := trace_bound hL hE hcut α β ha ht (lucas_trace α β ha hb ht n)
    (by linarith [log_lower n])
  have hv := Real.log_le_sub_one_of_pos (show (0:ℝ) < n / 1100 by positivity)
  rw [Real.log_div hnr.ne' (by norm_num)] at hv
  have h1 : log 1100 ≤ 8 := by beal_num
  have h2 : log 24 ≤ 4 := by beal_num
  linarith [log_lower n]

end LucasSpectral

end

/-! ## 2. Shared prime divisors of Lucas numbers -/

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace LucasSpectral

set_option maxHeartbeats 800000 in
lemma lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [lucas]; omega

set_option maxHeartbeats 800000 in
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

set_option maxHeartbeats 800000 in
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

set_option maxHeartbeats 800000 in
lemma lift_coprime {p : Nat.Primes} {x : PadicAlgCl p.val} {e : ℝ}
    (he : 0 < e) (hx : VExact p.val (x-1) e) {k : ℕ} (hk : ¬p.val ∣ k) :
    VExact p.val (x^k-1) e := by
  have hk0 : k ≠ 0 := by intro h; apply hk; simp [h]
  have ha := (VExact.natCast (p := p.val) hk0).mul hx
  rw [padicValNat.eq_zero_of_not_dvd hk, Nat.cast_zero, zero_add] at ha
  have hh := ha.add_of_lt (binomial_error he hx k) (by linarith)
  rwa [add_sub_cancel] at hh

set_option maxHeartbeats 800000 in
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

set_option maxHeartbeats 800000 in
lemma lucas_val {p : Nat.Primes} {α β : PadicAlgCl p.val}
    (hβ : VExact p.val β 0)
    (ht : ∀ n, (lucas n : PadicAlgCl p.val) = α^n + β^n) (n : ℕ) :
    VExact p.val ((α/β)^n+1) (padicValNat p.val (lucas n)) := by
  have he := (VExact.natCast (p := p.val) (lucas_pos n).ne').div (hβ.pow n)
  rw [mul_zero, sub_zero, ht, add_div, div_self (pow_ne_zero n hβ.ne), ← div_pow] at he
  exact he

set_option maxHeartbeats 800000 in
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

set_option maxHeartbeats 800000 in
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

set_option maxHeartbeats 800000 in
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

end

/-! ## 3. Large indices in the Lucas product -/

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace LucasSpectral

set_option maxHeartbeats 800000 in
lemma period_mod (k d : ℕ) (h0 : lucas d % k = lucas 0 % k)
    (h1 : lucas (d+1) % k = lucas 1 % k) (n : ℕ) :
    lucas (d+n) % k = lucas n % k := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ha hb =>
    rw [← Nat.add_assoc]
    change (lucas (d+n+1) + lucas (d+n)) % k = (lucas (n+1) + lucas n) % k
    rw [Nat.add_mod, Nat.add_mod (lucas (n+1)) (lucas n)]
    rw [← Nat.add_assoc] at hb
    rw [ha, hb]

set_option maxHeartbeats 800000 in
lemma periodic_ne (k d : ℕ) (hd : d > 0) (h0 : lucas d % k = lucas 0 % k)
    (h1 : lucas (d+1) % k = lucas 1 % k)
    (hs : ∀ j : Fin d, lucas j.val % k ≠ 0) (n : ℕ) : lucas n % k ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < d
    · exact hs ⟨n,h⟩
    · have e := period_mod k d h0 h1 (n-d)
      rw [Nat.add_sub_of_le (by omega : d ≤ n)] at e
      rw [e]
      exact ih (n-d) (by omega)

set_option maxHeartbeats 800000 in
lemma val_two (n : ℕ) : padicValNat 2 (lucas n) ≤ 2 := by
  have h := periodic_ne 8 12 (by decide) (by decide) (by decide) (by decide) n
  by_contra! hgt
  have hd : 2^3 ∣ lucas n := dvd_trans
    (pow_dvd_pow 2 (show 3 ≤ padicValNat 2 (lucas n) by omega)) pow_padicValNat_dvd
  exact h (Nat.mod_eq_zero_of_dvd hd)

set_option maxHeartbeats 800000 in
lemma val_five (n : ℕ) : padicValNat 5 (lucas n) = 0 := by
  have h := periodic_ne 5 4 (by decide) (by decide) (by decide) (by decide) n
  exact padicValNat.eq_zero_of_not_dvd (fun hd => h (Nat.mod_eq_zero_of_dvd hd))

set_option maxHeartbeats 800000 in
def vp (n : ℕ) (p : Nat.Primes) : ℝ := padicValNat p.val n

set_option maxHeartbeats 800000 in
lemma vp_sum (n : ℕ) : HasPrimeSum (vp n) (log n) := by
  apply (HasPrimeSum.factorization n).congr
  intro p
  simp only [vp, Nat.factorization_def _ p.property]

set_option maxHeartbeats 800000 in
def E (n : ℕ) (p : Nat.Primes) : ℝ :=
  if 7 ≤ p.val ∧ 3 ≤ padicValNat p.val (lucas n) then vp (lucas n) p else 0

set_option maxHeartbeats 800000 in
lemma E_fin (n : ℕ) : Function.HasFiniteSupport (E n) := by
  apply Set.Finite.subset (vp_sum (lucas n)).fin
  intro p
  simp only [Function.mem_support, E]
  split <;> simp

set_option maxHeartbeats 800000 in
lemma E_spec (n : ℕ) (p : Nat.Primes) :
    E n p = 0 ∨ (7 ≤ p.val ∧ 3 ≤ E n p ∧ E n p = padicValNat p.val (lucas n)) := by
  unfold E
  split
  next h =>
    exact Or.inr ⟨h.1, by unfold vp; exact_mod_cast h.2, rfl⟩
  next => exact Or.inl rfl

set_option maxHeartbeats 800000 in
lemma sums_mono {f g : Nat.Primes → ℝ} {x y : ℝ}
    (hf : HasPrimeSum f x) (hg : HasPrimeSum g y) (hle : ∀ p, f p ≤ g p) :
    x ≤ y := by
  rw [← hf.eq, ← hg.eq]
  apply finsum_le_finsum' (hf.fin.mul_left _) (hg.fin.mul_left _)
  intro p
  exact mul_le_mul_of_nonneg_right (hle p)
    (Real.log_nonneg (by exact_mod_cast p.property.one_le))

set_option maxHeartbeats 800000 in
lemma pointwise {t n : ℕ} (ht : 0 < t) (hn : 0 < n)
    (hd : ∀ p : ℕ, p.Prime → 7 ≤ p → 0 < padicValNat p (lucas n) →
      padicValNat p (lucas n) ≤ 2 → p ∣ t) (p : Nat.Primes) :
    vp (lucas n) p ≤ E n p + vp n p + 2 * vp t p +
        (if p.val = 2 then 2 else 0) + (if p.val = 3 then 1 else 0) := by
  have hnm : 0 ≤ vp t p := by unfold vp; positivity
  have hnn : 0 ≤ vp n p := by unfold vp; positivity
  have he : 0 ≤ E n p := by unfold E vp; split <;> positivity
  by_cases h2 : p.val = 2
  · have ht : vp (lucas n) p ≤ 2 := by unfold vp; rw [h2]; exact_mod_cast val_two n
    rw [if_pos h2, if_neg (show p.val ≠ 3 by omega)]
    linarith
  rw [if_neg h2]
  by_cases h3 : p.val = 3
  · have ht : vp (lucas n) p ≤ 1 + vp n p := by
      unfold vp; rw [h3]; exact_mod_cast val_three n hn
    rw [if_pos h3]
    linarith
  rw [if_neg h3]
  by_cases h5 : p.val = 5
  · have ht : vp (lucas n) p = 0 := by unfold vp; rw [h5, val_five]; simp
    linarith
  have hp : 7 ≤ p.val := by
    have h4 : p.val ≠ 4 := by have h := p.property; intro eq; rw [eq] at h; exact (by decide : ¬Nat.Prime 4) h
    have h6 : p.val ≠ 6 := by have h := p.property; intro eq; rw [eq] at h; exact (by decide : ¬Nat.Prime 6) h
    have := p.property.two_le
    omega
  by_cases hh : 3 ≤ padicValNat p.val (lucas n)
  · rw [E, if_pos ⟨hp,hh⟩]
    linarith
  have hl : padicValNat p.val (lucas n) ≤ 2 := by omega
  have hv : vp (lucas n) p ≤ 2 := by unfold vp; exact_mod_cast hl
  by_cases hz : 0 < padicValNat p.val (lucas n)
  · have h1 : 1 ≤ vp t p := by
      have h0 := p.property.factorization_pos_of_dvd ht.ne' (hd _ p.property hp hz hl)
      rw [Nat.factorization_def _ p.property] at h0
      unfold vp
      exact_mod_cast h0
    linarith
  · have ht : vp (lucas n) p = 0 := by
      unfold vp; rw [show padicValNat p.val (lucas n) = 0 by omega]; simp
    linarith

set_option maxHeartbeats 800000 in
/-- A prime with valuation one or two, avoiding a prescribed multiplier. -/
theorem escape (n : ℕ) (hn : 1100 ≤ n) (t : ℕ) (ht0 : 0 < t) (ht2 : t ≤ n^2) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ t ∧
        0 < padicValNat p (lucas n) ∧ padicValNat p (lucas n) ≤ 2 := by
  by_contra h
  have hall (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
      (ha : 0 < padicValNat p (lucas n)) (hb : padicValNat p (lucas n) ≤ 2) : p ∣ t :=
    by_contradiction (fun ht => h ⟨p,hp,h7,ht,ha,hb⟩)
  have hnp : 0 < n := by omega
  have he : HasPrimeSum (E n) (primeSum (E n)) := ⟨E_fin n, rfl⟩
  have ht := large_bound n hn he (E_spec n)
  have htwo : HasPrimeSum (fun p : Nat.Primes => if p.val = 2 then 2 else 0)
      (2*log 2) := by
    simpa only [Nat.cast_ofNat] using HasPrimeSum.single Nat.prime_two 2
  have hu := (((he.add (vp_sum n)).add
    ((vp_sum t).const_mul 2)).add htwo).add HasPrimeSum.three
  have hd := sums_mono (vp_sum (lucas n)) hu (pointwise ht0 hnp hall)
  have hle : log (t : ℝ) ≤ 2 * log (n : ℝ) := by
    have h1 : log (t : ℝ) ≤ log ((n : ℝ)^2) :=
      Real.log_le_log (by exact_mod_cast ht0) (by exact_mod_cast ht2)
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    exact h1
  have h12 : log 24 = 3 * log 2 + log 3 := by
    rw [show (24 : ℝ) = 2^3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Nat.cast_ofNat]
  have hl : (0:ℝ) < lucas n := by exact_mod_cast lucas_pos n
  rw [Real.log_mul (by norm_num) hl.ne'] at ht
  linarith

end LucasSpectral

end

/-! ## 4. A spectral upper bound for differences of conjugates -/

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace LucasSpectral

set_option maxHeartbeats 900000 in
lemma fib_formula {K : Type*} [Field K] (α β : K) (ha : α^2 = α+1) (hb : β^2 = β+1)
    (n : ℕ) : (α-β)*(Nat.fib n : K) = α^n - β^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    rw [Nat.fib_add_two, Nat.cast_add, mul_add, h0, h1, pow_add α n 2, pow_add β n 2, ha, hb]
    ring

set_option maxHeartbeats 900000 in
lemma disc_eq {K : Type*} [Field K] {α β : K} (ha : α^2 = α+1) (ht : α+β=1) :
    (α-β)^2 = 5 := by
  linear_combination 4 * ha + (β - 3*α + 1)*ht

set_option maxHeartbeats 900000 in
lemma fib_local {p : Nat.Primes} {m : ℝ} {n L : ℕ}
    {α β z : PadicAlgCl p.val} (ha : α^2 = α+1) (hb : β^2 = β+1)
    (hz : z^2 = α^n / β^n) (ht : α+β=1)
    (hL : (α-β) * (L : PadicAlgCl p.val) = α^n - β^n)
    (hn : L ≠ 0)
    (he : m = 0 ∨ (7 ≤ p.val ∧ 3 ≤ m ∧ m = padicValNat p.val L)) :
    Test p m (fun i => if i then z else -z) := by
  have hβ := (jet_of_quadratic hb).pow_loss n
  simp only [mul_zero] at hβ
  rcases he with rfl | ⟨hp,hm,hv⟩
  · have hα := (jet_of_quadratic ha).pow_loss n
    simp only [mul_zero] at hα
    have he := hα.div_loss hβ
    rw [← hz, sub_zero] at he
    have htwo : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) (if p.val=2 then 1 else 0) :=
      VExact.prime (by decide)
    have hj : JExact z 0 (-loss p) := by
      have h := he.of_pow htwo
      simp only [zero_div] at h
      apply h.mono
      unfold loss ram
      ring_nf
      exact le_rfl
    left
    refine ⟨rfl, fun i => ?_⟩
    cases i
    · exact hj.neg
    · exact hj
  · have hj := JExact.natCast (p := p.val) hn
    rw [← hv] at hj
    have hr : ram p = 0 := by simp [ram, show p.val ≠ 5 by omega]
    rw [hr] at hβ
    have htwo : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 := by
      simpa [show p.val ≠ 2 by omega] using
        (VExact.prime (p := p.val) Nat.prime_two)
    have hc : JExact (α-β) 0 (0-1) := by
      have h5 := JExact.natCast (p := p.val) (show (5 : ℕ) ≠ 0 by decide)
      have hd : ¬ p.val ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      rw [padicValNat.eq_zero_of_not_dvd hd, Nat.cast_zero, Nat.cast_ofNat,
        ← disc_eq ha ht] at h5
      simpa only [zero_div, sub_zero] using h5.of_pow htwo
    have he := (hc.mul_loss hj).div_loss (hβ.mono (show (0:ℝ)-1 ≤ 0-0 by norm_num))
    have eq : (α-β)*(L : PadicAlgCl p.val) / β^n = z^2 - 1 := by
      rw [hL, hz, sub_div, div_self hβ.val.ne]
    rw [eq, zero_add, sub_zero] at he
    exact active_of_square hp hm he

set_option maxHeartbeats 900000 in
theorem fib_estimate {n L : ℕ} (hn : L ≠ 0)
    {h M : ℝ} {E : Nat.Primes → ℝ} (hE : HasPrimeSum E M)
    (hcut : ∀ p : Nat.Primes, E p = 0 ∨
      (7 ≤ p.val ∧ 3 ≤ E p ∧ E p = padicValNat p.val L))
    (α β a b : Qbar)
    (ha : α^2 = α+1) (hb : β^2 = β+1)
    (ht : α+β=1) (hL : (α-β)*(L : Qbar) = α^n - β^n)
    (hA : a^2 = α^n) (hB : b^2 = β^n)
    (w : Qbar) (R : Finset Qbar)
    (hw : Shape.hex.Root w) (hs : inverseStable w R)
    (hR : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1)
    (hmem : ∀ i, signed a i / b ∈ R) (hcard : R.card ≤ 4)
    (hlarge : 9 ≤ h/3 + log 2)
    (harch : ∀ σ : Qbar →+* ℂ,
        log (‖σ a‖ ^ ((2:ℝ)/3) + ‖σ b‖ ^ ((2:ℝ)/3)) ≤ h/3 + log 2) :
    0.39 * M ≤ h / 3 + 6 := by
  apply upper hE w R (signed a) (fun _ => b) hw hs hR hmem hcard hlarge
  · intro i σ
    cases i <;> simpa [signed] using harch σ
  · intro p σ i
    have ha' : σ α ^ 2 = σ α + 1 := by simpa using congrArg σ ha
    have hb' : σ β ^ 2 = σ β + 1 := by simpa using congrArg σ hb
    have hu : VExact p.val ((σ a)^2) 0 := by
      rw [← map_pow, hA, map_pow]
      simpa only [mul_zero] using (unit_of_quadratic ha').pow n
    have hv : VExact p.val ((σ b)^2) 0 := by
      rw [← map_pow, hB, map_pow]
      simpa only [mul_zero] using (unit_of_quadratic hb').pow n
    have h1 : VExact p.val (σ (signed a i)) 0 := by
      have hu' : VExact p.val (σ a) 0 := by simpa using hu.of_pow (by decide)
      cases i
      · simpa [signed] using hu'.neg
      · exact hu'
    have h2 : VExact p.val (σ b) 0 := by simpa using hv.of_pow (by decide)
    simp [Shape.padMin, padVal, h1.log_eq, h2.log_eq]
  · intro p σ
    have ha' : σ α ^ 2 = σ α + 1 := by simpa using congrArg σ ha
    have hb' : σ β ^ 2 = σ β + 1 := by simpa using congrArg σ hb
    have ht' : σ α + σ β = 1 := by simpa using congrArg σ ht
    have hL' : (σ α-σ β)*(L : PadicAlgCl p.val) = σ α ^ n - σ β ^ n :=
      by simpa using congrArg σ hL
    have hz : (σ a / σ b)^2 = σ α ^ n / σ β ^ n := by
      rw [div_pow, ← map_pow, ← map_pow, hA, hB, map_pow, map_pow]
    have ht := fib_local ha' hb' hz ht' hL' hn (hcut p)
    have heq : (fun i => σ (signed a i) / σ b) =
        (fun i : Bool => if i then σ a / σ b else -(σ a / σ b)) := by
      funext i
      cases i <;> simp [signed, neg_div]
    rw [heq]
    exact ht

set_option maxHeartbeats 900000 in
lemma fib_conjugate {n : ℕ} {α β z : Qbar}
    (ha : α^2 = α+1) (htr : α + β = 1)
    (hz : z^2 = α^n/β^n) (σ : Qbar →+* Qbar) : σ z ∈ orbit z := by
  have h1 : σ α ^ 2 = σ α + 1 := by simpa using congrArg σ ha
  have ht : σ α + σ β = 1 := by simpa using congrArg σ htr
  have h2 : (σ α - α) * (σ α - β) = 0 := by
    linear_combination h1 - ha + (α - σ α)*htr
  have h3 : (σ z)^2 = (σ α)^n/(σ β)^n := by simpa using congrArg σ hz
  rw [in_orbit, h3]
  rcases mul_eq_zero.mp h2 with h|h
  · left
    have e := sub_eq_zero.mp h
    have e' : σ β = β := by rw [e] at ht; exact add_left_cancel (ht.trans htr.symm)
    rw [e, e', hz]
  · right
    have e := sub_eq_zero.mp h
    have e' : σ β = α := by
      rw [e] at ht
      exact add_left_cancel (ht.trans (htr.symm.trans (add_comm _ _)))
    rw [e, e', inv_pow, hz, inv_div]

set_option maxHeartbeats 900000 in
theorem fib_bound {n L : ℕ} (hn : L ≠ 0)
    {M : ℝ} {E : Nat.Primes → ℝ} (hE : HasPrimeSum E M)
    (hcut : ∀ p : Nat.Primes, E p = 0 ∨
      (7 ≤ p.val ∧ 3 ≤ E p ∧ E p = padicValNat p.val L))
    (α β : Qbar) (ha : α^2 = α+1) (htr : α+β=1)
    (hL : (α-β)*(L : Qbar) = α^n - β^n)
    (hlarge : 9 ≤ log (6*L)/3 + log 2) :
    0.39 * M ≤ log (6*L) / 3 + 6 := by
  classical
  have hp : α * β = -1 := by linear_combination α*htr - ha
  have hb : β^2 = β+1 := by linear_combination ha + (β - α)*htr
  have hna : α ≠ 0 := by intro h; simp [h] at hp
  have hnb : β ≠ 0 := by intro h; simp [h] at hp
  obtain ⟨a,hA⟩ := IsAlgClosed.exists_pow_nat_eq (α^n) (show 0 < 2 by decide)
  obtain ⟨b,hB⟩ := IsAlgClosed.exists_pow_nat_eq (β^n) (show 0 < 2 by decide)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : Qbar) (show 0 < 2 by decide)
  let w := (d-1)/2
  have hw : Shape.hex.Root w := by
    simp only [Shape.Root, Shape.e, Nat.cast_one, w]
    linear_combination hd/4
  let z := a/b
  have hz : z^2 = α^n/β^n := by
    rw [show z = a/b by rfl, div_pow, hA, hB]
  have h0 : z ≠ 0 := by
    intro h
    have hh := div_ne_zero (pow_ne_zero n hna) (pow_ne_zero n hnb)
    exact hh (by rw [← hz, h]; norm_num)
  have h1 : z^2 ≠ 1 := by
    intro h
    rw [hz] at h
    have he := (div_eq_one_iff_eq (pow_ne_zero n hnb)).mp h
    have hc : α-β ≠ 0 := by
      intro h0
      have h2 := disc_eq ha htr
      rw [h0] at h2
      norm_num at h2
    have hL0 : (L : Qbar) = 0 := (mul_eq_zero.mp (hL.trans (sub_eq_zero.mpr he))).resolve_left hc
    exact hn (by exact_mod_cast hL0)
  apply fib_estimate hn hE hcut α β a b ha hb htr hL hA hB w (orbit z) hw
    (orbit_stable w (fib_conjugate ha htr hz)) (orbit_avoid h0 h1)
    _ (orbit_size z) hlarge
  · intro σ
    have he : (σ a)^2 - (σ b)^2 = σ (α-β) * (L : ℂ) := by
      rw [← map_pow, ← map_pow, hA, hB, ← map_sub, ← hL, map_mul, map_natCast]
    have hd : ‖σ (α-β)‖^2 = 5 := by
      rw [← norm_pow, ← map_pow, disc_eq ha htr, map_ofNat]
      norm_num
    have h1c : 1 ≤ ‖σ (α-β)‖ := by nlinarith [norm_nonneg (σ (α-β))]
    have h3c : ‖σ (α-β)‖ ≤ 3 := by nlinarith
    have hLn : (1:ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hv : 1 ≤ ‖σ (α-β)‖ * (L : ℝ) := one_le_mul_of_one_le_of_one_le h1c hLn
    refine le_trans (arch_bound _ _ _ hv ?_ ?_) ?_
    · rw [he, norm_mul]
      simp
    · rw [← norm_mul, ← map_pow, ← map_pow, hA, hB, ← map_mul, ← mul_pow, hp,
        map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow]
    · have hlog := Real.log_le_log (show 0 < 2 * (‖σ (α-β)‖ * (L : ℝ)) by linarith)
        (show 2 * (‖σ (α-β)‖ * (L : ℝ)) ≤ 6 * (L : ℝ) by nlinarith)
      linarith
  · intro i
    cases i <;> simp [signed, orbit, z, neg_div]

set_option maxHeartbeats 900000 in
lemma fib_lower (n : ℕ) : (3/2:ℝ)^(n+1) ≤ 6 * Nat.fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num [Nat.fib_add_two]
  | more n h0 h1 =>
    rw [show n+2+1 = n+1+2 by omega, Nat.fib_add_two, Nat.cast_add, pow_add _ (n+1) 2]
    rw [pow_succ _ (n+1)] at h1
    linarith [show (0:ℝ) ≤ (3/2:ℝ)^(n+1) by positivity]

set_option maxHeartbeats 900000 in
lemma fib_log_lower (n : ℕ) (hn : 0 < n) :
    0.4 * n ≤ log (6 * Nat.fib n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Real.log_le_log (by positivity) (fib_lower k)
  rw [Real.log_pow] at h
  have hr : (0.4:ℝ) ≤ log (3/2) := by beal_num
  nlinarith [Nat.cast_nonneg (α := ℝ) (k+1)]

set_option maxHeartbeats 900000 in
theorem fib_large_bound (n : ℕ) (hn : 1100 ≤ n)
    {M : ℝ} {E : Nat.Primes → ℝ} (hE : HasPrimeSum E M)
    (hcut : ∀ p : Nat.Primes, E p = 0 ∨
      (7 ≤ p.val ∧ 3 ≤ E p ∧ E p = padicValNat p.val (Nat.fib n))) :
    M < log (6*Nat.fib n) - log 2160 - 5 * log n := by
  have hnR : (1100 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by linarith
  have hn' : 0 < n := by omega
  have hL := (Nat.fib_pos.mpr hn').ne'
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (5 : Qbar) (show 0 < 2 by decide)
  let α := (1+c)/2
  let β := (1-c)/2
  have ha : α^2 = α+1 := by dsimp [α]; linear_combination hc/4
  have hb : β^2 = β+1 := by dsimp [β]; linear_combination hc/4
  have ht : α+β=1 := by dsimp [α,β]; ring
  have hlog : 0 ≤ log 2 := by beal_num
  have hu := fib_bound hL hE hcut α β ha ht (fib_formula α β ha hb n)
    (by linarith [fib_log_lower n hn'])
  have hv := Real.log_le_sub_one_of_pos (show (0:ℝ) < n / 1100 by positivity)
  rw [Real.log_div hnr.ne' (by norm_num)] at hv
  have h1 : log 1100 ≤ 8 := by beal_num
  have h2 : log 2160 ≤ 8 := by beal_num
  linarith [fib_log_lower n hn']

end LucasSpectral

end

/-! ## 5. Large indices in the Fibonacci product -/

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace LucasSpectral

set_option maxHeartbeats 900000 in
lemma fib_unit_val {p : Nat.Primes} (n : ℕ) (hn : 0 < n)
    {α β : PadicAlgCl p.val} (ha : α^2 = α+1) (hb : β^2 = β+1) (ht : α+β=1) :
    VExact p.val ((α/β)^n-1) (ram p + padicValNat p.val (Nat.fib n)) := by
  have hd : VExact p.val (α-β) (ram p) := by
    have he : VExact p.val ((α-β)^2) (if p.val=5 then 1 else 0) := by
      rw [disc_eq ha ht]
      simpa only [Nat.cast_ofNat] using
        (VExact.prime (p := p.val) (show Nat.Prime 5 by decide))
    have hs := he.of_pow (by decide)
    by_cases hp : p.val = 5 <;> simpa [ram, hp] using hs
  have hβ := unit_of_quadratic hb
  have he := (hd.mul (VExact.natCast (Nat.fib_pos.mpr hn).ne')).div (hβ.pow n)
  rw [mul_zero, sub_zero, fib_formula α β ha hb, sub_div, div_self (pow_ne_zero n hβ.ne),
      ← div_pow] at he
  exact he

set_option maxHeartbeats 900000 in
lemma lift_high {p : Nat.Primes} {x : PadicAlgCl p.val} {e : ℝ} (he : 1 < e)
    (hx : VExact p.val (x-1) e) (n : ℕ) (hn : n ≠ 0) :
    VExact p.val (x^n - 1) (e + padicValNat p.val n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p.val ∣ n
    · obtain ⟨k,rfl⟩ := h
      have hk : k ≠ 0 := right_ne_zero_of_mul hn
      have hlt : k < p.val * k := by
        simpa using (Nat.mul_lt_mul_of_pos_right p.property.one_lt (Nat.pos_of_ne_zero hk))
      have h1 := ih k hlt hk
      have hv := (VExact.natCast (p := p.val) p.property.ne_zero)
      rw [padicValNat.self p.property.one_lt, Nat.cast_one] at hv
      have hnn := Nat.cast_nonneg (α := ℝ) (padicValNat p.val k)
      have h2 := (hv.mul h1).add_of_lt (binomial_error (by linarith) h1 p.val) (by linarith)
      rw [add_sub_cancel] at h2
      rw [Nat.mul_comm, pow_mul, padicValNat.mul hk p.property.ne_zero,
        padicValNat.self p.property.one_lt, Nat.cast_add, Nat.cast_one,
        ← add_assoc, add_comm _ (1:ℝ)]
      exact h2
    · rw [padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero, add_zero]
      exact lift_coprime (by linarith) hx h

set_option maxHeartbeats 900000 in
lemma fib_lift_bound (p : Nat.Primes) (r : ℕ) (hr : 0 < r)
    (ht : 1 < ram p + padicValNat p.val (Nat.fib r)) (n : ℕ) (hn : 0 < n) :
    padicValNat p.val (Nat.fib n) ≤ padicValNat p.val (Nat.fib r) + padicValNat p.val n := by
  obtain ⟨α,β,ha,hb,htr,_⟩ := roots p
  have ho := lift_high ht (fib_unit_val r hr ha hb htr) n hn.ne'
  rw [← pow_mul, add_assoc] at ho
  have he := fib_unit_val (r*n) (Nat.mul_pos hr hn) ha hb htr
  have heq : padicValNat p.val (Nat.fib (r*n)) =
      padicValNat p.val (Nat.fib r) + padicValNat p.val n := by
    exact_mod_cast add_left_cancel (he.unique ho)
  rw [← heq]
  apply (padicValNat_dvd_iff_le (Nat.fib_pos.mpr (Nat.mul_pos hr hn)).ne').mp
  exact dvd_trans pow_padicValNat_dvd (Nat.isDvdSequence_fib n (r*n) (dvd_mul_left n r))

set_option maxHeartbeats 900000 in
lemma fib_small_prime_bounds (n : ℕ) (hn : 0 < n) :
    padicValNat 2 (Nat.fib n) ≤ 3 + padicValNat 2 n ∧
    padicValNat 3 (Nat.fib n) ≤ 2 + padicValNat 3 n ∧
    padicValNat 5 (Nat.fib n) ≤ 1 + padicValNat 5 n := by
  have a : padicValNat 2 (Nat.fib 6) = 3 := by
    rw [show Nat.fib 6 = 2^3 by decide, padicValNat.pow, padicValNat.self (by decide), mul_one]
  have b : padicValNat 3 (Nat.fib 12) = 2 := by
    rw [show Nat.fib 12 = 3^2*16 by decide, padicValNat.mul (by decide) (by decide),
      padicValNat.pow, padicValNat.self (by decide), mul_one,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 16), add_zero]
  have c : padicValNat 5 (Nat.fib 5) = 1 := by
    rw [show Nat.fib 5 = 5 by decide, padicValNat.self (by decide)]
  refine ⟨?_,?_,?_⟩
  · rw [← a]
    apply fib_lift_bound ⟨2, Nat.prime_two⟩ 6 (by decide) _ n hn
    change (1 : ℝ) < ram ⟨2, Nat.prime_two⟩ + padicValNat 2 (Nat.fib 6)
    rw [a]
    norm_num [ram]
  · rw [← b]
    apply fib_lift_bound ⟨3, Nat.prime_three⟩ 12 (by decide) _ n hn
    change (1 : ℝ) < ram ⟨3, Nat.prime_three⟩ + padicValNat 3 (Nat.fib 12)
    rw [b]
    norm_num [ram]
  · rw [← c]
    apply fib_lift_bound ⟨5, by decide⟩ 5 (by decide) _ n hn
    norm_num [ram, c]

set_option maxHeartbeats 900000 in
def fibE (n : ℕ) (p : Nat.Primes) : ℝ :=
  if 7 ≤ p.val ∧ 3 ≤ padicValNat p.val (Nat.fib n) then vp (Nat.fib n) p else 0

set_option maxHeartbeats 900000 in
lemma fibE_fin (n : ℕ) : Function.HasFiniteSupport (fibE n) := by
  apply Set.Finite.subset (vp_sum (Nat.fib n)).fin
  intro p
  simp only [Function.mem_support, fibE]
  split <;> simp

set_option maxHeartbeats 900000 in
lemma fibE_spec (n : ℕ) (p : Nat.Primes) :
    fibE n p = 0 ∨ (7 ≤ p.val ∧ 3 ≤ fibE n p ∧ fibE n p = padicValNat p.val (Nat.fib n)) := by
  unfold fibE
  split
  next h =>
    exact Or.inr ⟨h.1, by unfold vp; exact_mod_cast h.2, rfl⟩
  next => exact Or.inl rfl

set_option maxHeartbeats 900000 in
lemma fib_pointwise {t n : ℕ} (ht : 0 < t) (hn : 0 < n)
    (hd : ∀ p : ℕ, p.Prime → 7 ≤ p → 0 < padicValNat p (Nat.fib n) →
      padicValNat p (Nat.fib n) ≤ 2 → p ∣ t) (p : Nat.Primes) :
    vp (Nat.fib n) p ≤ fibE n p + vp n p + 2 * vp t p +
        (if p.val = 2 then 3 else 0) + (if p.val = 3 then 2 else 0) +
        (if p.val = 5 then 1 else 0) := by
  have hnm : 0 ≤ vp t p := by unfold vp; positivity
  have hnn : 0 ≤ vp n p := by unfold vp; positivity
  have he : 0 ≤ fibE n p := by unfold fibE vp; split <;> positivity
  obtain ⟨h2', h3', h5'⟩ := fib_small_prime_bounds n hn
  by_cases h2 : p.val = 2
  · have ht : vp (Nat.fib n) p ≤ 3 + vp n p := by unfold vp; rw [h2]; exact_mod_cast h2'
    rw [if_pos h2, if_neg (show p.val ≠ 3 by omega), if_neg (show p.val ≠ 5 by omega)]
    linarith
  rw [if_neg h2]
  by_cases h3 : p.val = 3
  · have ht : vp (Nat.fib n) p ≤ 2 + vp n p := by unfold vp; rw [h3]; exact_mod_cast h3'
    rw [if_pos h3, if_neg (show p.val ≠ 5 by omega)]
    linarith
  rw [if_neg h3]
  by_cases h5 : p.val = 5
  · have ht : vp (Nat.fib n) p ≤ 1 + vp n p := by unfold vp; rw [h5]; exact_mod_cast h5'
    rw [if_pos h5]
    linarith
  rw [if_neg h5]
  have hp : 7 ≤ p.val := by
    have h4 : p.val ≠ 4 := by have h := p.property; intro eq; rw [eq] at h; exact (by decide : ¬Nat.Prime 4) h
    have h6 : p.val ≠ 6 := by have h := p.property; intro eq; rw [eq] at h; exact (by decide : ¬Nat.Prime 6) h
    have := p.property.two_le
    omega
  by_cases hh : 3 ≤ padicValNat p.val (Nat.fib n)
  · rw [fibE, if_pos ⟨hp,hh⟩]
    linarith
  have hl : padicValNat p.val (Nat.fib n) ≤ 2 := by omega
  have hv : vp (Nat.fib n) p ≤ 2 := by unfold vp; exact_mod_cast hl
  by_cases hz : 0 < padicValNat p.val (Nat.fib n)
  · have h1 : 1 ≤ vp t p := by
      have h0 := p.property.factorization_pos_of_dvd ht.ne' (hd _ p.property hp hz hl)
      rw [Nat.factorization_def _ p.property] at h0
      unfold vp
      exact_mod_cast h0
    linarith
  · have ht : vp (Nat.fib n) p = 0 := by
      unfold vp; rw [show padicValNat p.val (Nat.fib n) = 0 by omega]; simp
    linarith

set_option maxHeartbeats 900000 in
/-- A prime with valuation one or two, avoiding a prescribed multiplier. -/
theorem fib_escape (n : ℕ) (hn : 1100 ≤ n) (t : ℕ) (ht0 : 0 < t) (ht2 : t ≤ n^2) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ t ∧
        0 < padicValNat p (Nat.fib n) ∧ padicValNat p (Nat.fib n) ≤ 2 := by
  by_contra h
  have hall (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
      (ha : 0 < padicValNat p (Nat.fib n)) (hb : padicValNat p (Nat.fib n) ≤ 2) : p ∣ t :=
    by_contradiction (fun ht => h ⟨p,hp,h7,ht,ha,hb⟩)
  have hnp : 0 < n := by omega
  have he : HasPrimeSum (fibE n) (primeSum (fibE n)) := ⟨fibE_fin n, rfl⟩
  have ht := fib_large_bound n hn he (fibE_spec n)
  have htwo : HasPrimeSum (fun p : Nat.Primes => if p.val = 2 then 3 else 0)
      (3*log 2) := by
    simpa only [Nat.cast_ofNat] using HasPrimeSum.single Nat.prime_two 3
  have hthree : HasPrimeSum (fun p : Nat.Primes => if p.val = 3 then 2 else 0)
      (2*log 3) := by
    simpa only [Nat.cast_ofNat] using HasPrimeSum.single Nat.prime_three 2
  have hfive : HasPrimeSum (fun p : Nat.Primes => if p.val = 5 then 1 else 0)
      (log 5) := by
    simpa only [Nat.cast_ofNat, one_mul] using HasPrimeSum.single (show Nat.Prime 5 by decide) 1
  have hu := ((((he.add (vp_sum n)).add
    ((vp_sum t).const_mul 2)).add htwo).add hthree).add hfive
  have hd := sums_mono (vp_sum (Nat.fib n)) hu (fib_pointwise ht0 hnp hall)
  have hle : log (t : ℝ) ≤ 2 * log (n : ℝ) := by
    have h1 : log (t : ℝ) ≤ log ((n : ℝ)^2) :=
      Real.log_le_log (by exact_mod_cast ht0) (by exact_mod_cast ht2)
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    exact h1
  have h12 : log 2160 = log 6 + 3 * log 2 + 2 * log 3 + log 5 := by
    rw [show (2160 : ℝ) = 6 * 2^3 * 3^2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hl : (0:ℝ) < Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr hnp
  rw [Real.log_mul (by norm_num) hl.ne'] at ht
  linarith

end LucasSpectral

end

open OMA.S_mo_485037

theorem lucas_eq_spectral (n : ℕ) : lucas n = LucasSpectral.lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 => rw [lucas,LucasSpectral.lucas,h0,h1]

theorem Stark.prime_divisor : OMA.R_mo_485037_R2.H1 := by
  intro n hn x hx t ht ht2
  rcases hx with rfl|rfl
  · exact LucasSpectral.fib_escape n hn t ht ht2
  · rw [lucas_eq_spectral]
    exact LucasSpectral.escape n hn t ht ht2

open OMA.S_mo_485037

/-! ## 13. A certificate for rejecting perfect powers -/

section
/- Finite certificate. The entries are suggestions. Lean checks the coverage of
   exponents, primality of every auxiliary modulus, and every use of the test. -/
namespace Sun

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def exponents : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def tests : ℕ → List ℕ
  | 2 => [18,68,21,29,6,3,15,5,1,2,8,9,11,14,20,23]
  | 3 => [26,54,22,14,6,2,4,10]
  | 5 => [26,20,14,6,2,8,12,30,36]
  | 7 => [66,6,10,4,16]
  | 11 => [32,6,8,2]
  | 13 => [10,6,4,12]
  | 17 => [26,6,8,14]
  | 19 => [10,24,12]
  | 23 => [12,6,2,26]
  | 29 => [12,8,2,18]
  | 31 => [22,10,12]
  | 37 => [16,6,4]
  | 41 => [20,2,18]
  | 43 => [10,4]
  | 47 => [6,14,20]
  | 53 => [20,2,14,32]
  | 59 => [14,12,18]
  | 61 => [6,12,16]
  | 67 => [24,4,28,30]
  | 71 => [12,8,18,26]
  | 73 => [24,4]
  | 79 => [18,4]
  | 83 => [6,2,12]
  | 89 => [2,24,12,30]
  | _ => []

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma exponents_ok : ∀ q : Fin 97, q.val.Prime → q.val ∈ exponents := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma small_prime {n : ℕ} (h : 2 ≤ n ∧ n < 53^2 ∧
    Nat.gcd n (Nat.factorial (min (n-1) 52)) = 1) : n.Prime := by
  obtain ⟨ha,hb,hc⟩ := h
  by_contra h
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) h
  have hu : n.minFac ≤ 52 := by
    by_contra! ht
    have := Nat.pow_le_pow_left (by omega : 53 ≤ n.minFac) 2
    omega
  have hl := (Nat.not_prime_iff_minFac_lt ha).mp h
  have hd := Nat.dvd_factorial hp.pos (le_min (by omega : n.minFac ≤ n-1) hu)
  have he := Nat.dvd_gcd (Nat.minFac_dvd n) hd
  rw [hc] at he
  exact hp.ne_one (Nat.eq_one_of_dvd_one he)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma tests_ok : ∀ q ∈ exponents, ∀ k ∈ tests q, (q*k+1).Prime := by
  have h : ∀ q ∈ exponents, ∀ k ∈ tests q, 2 ≤ q*k+1 ∧ q*k+1 < 53^2 ∧
      Nat.gcd (q*k+1) (Nat.factorial (min (q*k+1-1) 52)) = 1 := by decide +kernel
  exact fun q hq k hk => small_prime (h q hq k hk)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def witness (r q k : ℕ) : Bool :=
  let p := q*k+1
  1 < ((r % p)^k % p)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def reject (r : ℕ) : Bool :=
  1 < r && (r < 2^97 || (r < 256^97 && Nat.gcd r (Nat.factorial 255) == 1)) &&
    exponents.all (fun q => (tests q).any (fun k => witness r q k))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def isolate (x P : ℕ) : ℕ := x / Nat.gcd x ((P%x)^1024)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def pass (x P : ℕ) : Bool :=
  let r := isolate x P
  x % r == 0 && Nat.gcd r (x/r) == 1 && Nat.gcd r P == 1 && reject r

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | j+1, x, y, P => pass x P && run j y (x+y) (P*x)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma witness_sound {q k b : ℕ} (hp : (q*k+1).Prime)
    (h : witness (b^q) q k = true) : False := by
  let p := q*k+1
  let _ : Fact p.Prime := ⟨hp⟩
  have he : 1 < ((b^q % p)^k % p) := of_decide_eq_true h
  rw [← Nat.pow_mod, ← pow_mul, show q*k=p-1 by dsimp [p]] at he
  by_cases hb : (b : ZMod p) = 0
  · have hz : (b^(p-1) : ℕ) % p = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have hv : p-1 ≠ 0 := by have : 1 < p := hp.one_lt; omega
      rw [Nat.cast_pow, hb, zero_pow hv]
    omega
  · have hz : (b^(p-1) : ℕ) % p = 1 % p := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [Nat.cast_pow, Nat.cast_one]
      exact ZMod.pow_card_sub_one_eq_one hb
    rw [hz, Nat.mod_eq_of_lt (show 1 < p from hp.one_lt)] at he
    omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma reject_sound {r b q : ℕ} (hr : reject r = true) (hq : q.Prime) (he : r=b^q) :
    False := by
  simp only [reject, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.any_eq_true] at hr
  obtain ⟨⟨hr,hm⟩,ht⟩ := hr
  have hb : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp [hq.ne_zero] at he <;> omega
  have hq97 : q < 97 := by
    by_contra! h
    rcases hm with h0 | ⟨h0,h1⟩
    · exact (not_le_of_gt h0) (he.symm ▸
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h) (Nat.pow_le_pow_left hb _))
    · have hb' : 256 ≤ b := by
        by_contra! h2
        have hd : b ∣ r := he.symm ▸ dvd_pow_self _ hq.ne_zero
        have hcp : Nat.Coprime r (Nat.factorial 255) := h1
        have := (hcp.of_dvd_left hd).eq_one_of_dvd
          (Nat.dvd_factorial (by omega : 0 < b) (by omega : b ≤ 255))
        omega
      exact (not_le_of_gt h0) (he.symm ▸
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 256) h) (Nat.pow_le_pow_left hb' _))
  have hmem : q ∈ exponents := exponents_ok ⟨q,hq97⟩ hq
  obtain ⟨k,hk,hw⟩ := ht q hmem
  rw [he] at hw
  exact witness_sound (tests_ok q hmem k hk) hw

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma pass_sound {x P y b q : ℕ} (hx : 0 < x) (hy : 0 < y) (hyP : y ∣ P)
    (h : pass x P = true) (hq : q.Prime) (he : y*x = b^q) : False := by
  let r := isolate x P
  have hx' : x % r = 0 ∧ Nat.gcd r (x/r)=1 ∧ Nat.gcd r P=1 ∧ reject r = true := by
    simp only [pass, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  obtain ⟨hd,hg,hc,hr⟩ := hx'
  have hrp : 0 < r := by
    by_contra! hh
    rw [show r=0 by omega, Nat.mod_zero] at hd
    omega
  have hd' := Nat.dvd_of_mod_eq_zero hd
  have hdiv := Nat.div_pos (Nat.le_of_dvd hx hd') hrp
  have heq : r*((x/r)*y)=b^q := by rw [← mul_assoc, Nat.mul_div_cancel' hd', mul_comm, he]
  have hcop : r.Coprime P := hc
  have hcop' : r.Coprime (x/r) := hg
  obtain ⟨a,ha⟩ := OMA.R_mo_485037_R2.Sun.coprime_power hrp (Nat.mul_pos hdiv hy) (hcop'.mul_right (hcop.of_dvd_right hyP)) heq
  exact reject_sound hr hq ha

end Sun

end

/-! ## 14. Propagation to all previous factors -/

section
namespace Sun
open Nat (fib)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma run_sound {s : ℕ → ℕ} {lo : ℕ}
    (spos : ∀ k, lo ≤ k → 0 < s k) (sadd : ∀ k, s (k+2) = s k + s (k+1))
    (j i P : ℕ) (hprev : ∀ t, lo ≤ t → t < i → s t ∣ P)
    (hcheck : run j (s i) (s (i+1)) P = true)
    {m n b q : ℕ} (hm : lo ≤ m) (hmn : m < n) (hi : i ≤ n) (hn : n < i+j)
    (hq : q.Prime) (he : s m * s n = b^q) : False := by
  induction j generalizing i P with
  | zero => omega
  | succ j ih =>
    rw [run, Bool.and_eq_true] at hcheck
    by_cases e : i=n
    · subst n
      exact pass_sound (spos i (by omega)) (spos m hm) (hprev m hm hmn) hcheck.1 hq he
    · apply ih (i+1) (P * s i) _ _ (by omega) (by omega)
      · intro t ht hti
        by_cases h : t=i
        · rw [h]; exact dvd_mul_left _ _
        · exact dvd_mul_of_dvd_left (hprev t ht (by omega)) _
      · rw [sadd]
        exact hcheck.2

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma fib_small : ∀ i j : Fin 13, 2 < i.val → i.val < j.val →
    fib i.val * fib j.val = 2^4 ∨ reject (fib i.val * fib j.val) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma lucas_small : ∀ i j : Fin 7, i.val < j.val →
    lucas i.val * lucas j.val = 2^3 ∨ lucas i.val * lucas j.val = 6^2 ∨ lucas i.val * lucas j.val = 2^2 ∨
    reject (lucas i.val * lucas j.val) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma fib_prefix : ∀ t : Fin 13, 3 ≤ t.val → fib t.val ∣ 1570247078400 := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma lucas_prefix : ∀ t : Fin 7, lucas t.val ∣ 33264 := by decide +kernel

end Sun

end

/-! ## 15. The two finite computations, including their exceptional pairs -/

section
namespace Sun
open Nat (fib)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Starts at F₁₃, after all products with n ≤ 12 have been handled. -/
lemma fib_certificate : run 1088 233 377 1570247078400 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Starts at L₇, after all products with n ≤ 6 have been handled. -/
lemma lucas_certificate : run 1094 29 47 33264 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem finite_fib {m n b q : ℕ} (hm : 2 < m) (hmn : m < n) (hn : n ≤ 1100)
    (hq : q.Prime) (he : fib m * fib n = b^q) : fib m * fib n = 2^4 := by
  by_cases hi : n < 13
  · rcases fib_small ⟨m,by omega⟩ ⟨n,hi⟩ hm hmn with h|h
    · exact h
    · exact False.elim (reject_sound h hq he)
  · exfalso
    exact run_sound (s := fib) (lo := 3)
      (fun k hk => Nat.fib_pos.mpr (by omega)) (fun _ => Nat.fib_add_two)
      1088 13 1570247078400 (fun t ht ht' => fib_prefix ⟨t,ht'⟩ ht)
      (by rw [show fib 13 = 233 by decide, show fib (13+1) = 377 by decide]; exact fib_certificate)
      hm hmn (by omega) (by omega) hq he

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem finite_lucas {m n b q : ℕ} (hmn : m < n) (hn : n ≤ 1100)
    (hq : q.Prime) (he : lucas m * lucas n = b^q) :
    lucas m * lucas n = 2^3 ∨ lucas m * lucas n = 6^2 ∨ lucas m * lucas n = 2^2 := by
  by_cases hi : n < 7
  · rcases lucas_small ⟨m,by omega⟩ ⟨n,hi⟩ hmn with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact False.elim (reject_sound h hq he)
  · exfalso
    exact run_sound (s := lucas) (lo := 0) (fun k _ => OMA.R_mo_485037_R2.Sun.Lpos k) (fun k => by rw [lucas,add_comm])
      1094 7 33264 (fun t _ ht => lucas_prefix ⟨t,ht⟩)
      (by rw [show lucas 7 = 29 by decide, show lucas (7+1) = 47 by decide]; exact lucas_certificate)
      (Nat.zero_le m) hmn (by omega) (by omega) hq he

end Sun

end

theorem Stark.bounded_cases : OMA.R_mo_485037_R2.H2 := by
  constructor
  · exact fun _ _ _ _ => Sun.finite_fib
  · exact fun _ _ _ _ => Sun.finite_lucas

theorem Stark.classification : type_of% @OMA.S_mo_485037.main :=
  OMA.R_mo_485037_R2.main Stark.prime_divisor Stark.bounded_cases

/- The value classifications also give the complete list of index pairs. -/
namespace SunPairs

open OMA.S_mo_485037

lemma positive_L (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [lucas]; omega

lemma large_L (n : ℕ) (h : 8 ≤ n) : 36 < lucas n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change 36 < lucas (k+2)
    rw [lucas]
    change 36 < lucas (k+1) at ih
    omega

theorem fib_indices (m n : ℕ) (hm : 2 < m) (hmn : m < n) :
    IsPerfectPower (Nat.fib m * Nat.fib n) ↔ m = 3 ∧ n = 6 := by
  constructor
  · intro h
    have he : Nat.fib m * Nat.fib n ∈ ({2^4} : Set ℕ) := by
      rw [← Stark.classification.1]
      exact ⟨h,m,n,hm,hmn,rfl⟩
    change Nat.fib m * Nat.fib n = 2^4 at he
    have hl := Nat.le_mul_of_pos_left (Nat.fib n) (Nat.fib_pos.mpr (by omega : 0 < m))
    have hn : n < 8 := by
      by_contra! hk
      have hb := Nat.fib_mono hk
      rw [show Nat.fib 8 = 21 by decide] at hb
      omega
    have test : ∀ i j : Fin 8, 2 < i.val → i.val < j.val →
        Nat.fib i.val * Nat.fib j.val = 2^4 → i.val = 3 ∧ j.val = 6 := by decide +kernel
    exact test ⟨m,by omega⟩ ⟨n,hn⟩ hm hmn he
  · rintro ⟨rfl,rfl⟩
    exact ⟨2,4,by decide,by decide,by decide⟩

theorem lucas_indices (m n : ℕ) (hmn : m < n) :
    IsPerfectPower (lucas m * lucas n) ↔
      (m=0 ∧ n=3) ∨ (m=0 ∧ n=6) ∨ (m=1 ∧ n=3) := by
  constructor
  · intro h
    have he : lucas m * lucas n ∈ ({2^3,6^2,2^2} : Set ℕ) := by
      rw [← Stark.classification.2]
      exact ⟨h,m,n,hmn,rfl⟩
    change lucas m * lucas n = 2^3 ∨ lucas m * lucas n = 6^2 ∨ lucas m * lucas n = 2^2 at he
    have hl := Nat.le_mul_of_pos_left (lucas n) (positive_L m)
    have hn : n < 8 := by
      by_contra! hk
      have := large_L n hk
      omega
    have test : ∀ i j : Fin 8, i.val < j.val →
        (lucas i.val * lucas j.val = 2^3 ∨ lucas i.val * lucas j.val = 6^2 ∨
         lucas i.val * lucas j.val = 2^2) →
        (i.val=0 ∧ j.val=3) ∨ (i.val=0 ∧ j.val=6) ∨ (i.val=1 ∧ j.val=3) := by decide +kernel
    exact test ⟨m,by omega⟩ ⟨n,hn⟩ hmn he
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨2,3,by decide,by decide,by decide⟩
    · exact ⟨6,2,by decide,by decide,by decide⟩
    · exact ⟨2,2,by decide,by decide,by decide⟩

end SunPairs

theorem OMA.solution : type_of% @OMA.S_mo_485037.main := Stark.classification
