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
import OMAReductions.R_mo_485037_R2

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

theorem OMA.solution : OMA.R_mo_485037_R2.H2 := by
  constructor
  · exact fun _ _ _ _ => Sun.finite_fib
  · exact fun _ _ _ _ => Sun.finite_lucas
