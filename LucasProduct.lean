/-
Perfect powers among products of two Lucas numbers, Vincent M. Stark (2026).
AI-assisted proof of the lower bound and comparison for all n at least 1100.
-/
import LucasArithmetic
noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace LucasSpectral
set_option autoImplicit false
set_option maxHeartbeats 800000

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

lemma val_two (n : ℕ) : padicValNat 2 (lucas n) ≤ 2 := by
  have h := periodic_ne 8 12 (by decide) (by decide) (by decide) (by decide) n
  by_contra! hgt
  have hd : 2^3 ∣ lucas n := dvd_trans
    (pow_dvd_pow 2 (show 3 ≤ padicValNat 2 (lucas n) by omega)) pow_padicValNat_dvd
  exact h (Nat.mod_eq_zero_of_dvd hd)

lemma val_five (n : ℕ) : padicValNat 5 (lucas n) = 0 := by
  have h := periodic_ne 5 4 (by decide) (by decide) (by decide) (by decide) n
  exact padicValNat.eq_zero_of_not_dvd (fun hd => h (Nat.mod_eq_zero_of_dvd hd))

def vp (n : ℕ) (p : Nat.Primes) : ℝ := padicValNat p.val n

lemma vp_sum (n : ℕ) : HasPrimeSum (vp n) (log n) := by
  apply (HasPrimeSum.factorization n).congr
  intro p
  simp only [vp, Nat.factorization_def _ p.property]

def E (n : ℕ) (p : Nat.Primes) : ℝ :=
  if 7 ≤ p.val ∧ 3 ≤ padicValNat p.val (lucas n) then vp (lucas n) p else 0

lemma E_fin (n : ℕ) : Function.HasFiniteSupport (E n) := by
  apply Set.Finite.subset (vp_sum (lucas n)).fin
  intro p
  simp only [Function.mem_support, E]
  split <;> simp

lemma E_spec (n : ℕ) (p : Nat.Primes) :
    E n p = 0 ∨ (7 ≤ p.val ∧ 3 ≤ E n p ∧ E n p = padicValNat p.val (lucas n)) := by
  unfold E
  split
  next h =>
    exact Or.inr ⟨h.1, by unfold vp; exact_mod_cast h.2, rfl⟩
  next => exact Or.inl rfl

lemma sums_mono {f g : Nat.Primes → ℝ} {x y : ℝ}
    (hf : HasPrimeSum f x) (hg : HasPrimeSum g y) (hle : ∀ p, f p ≤ g p) :
    x ≤ y := by
  rw [← hf.eq, ← hg.eq]
  apply finsum_le_finsum (hf.fin.mul_left _) (hg.fin.mul_left _)
  intro p
  exact mul_le_mul_of_nonneg_right (hle p)
    (Real.log_nonneg (by exact_mod_cast p.property.one_le))

lemma pointwise {m n a q : ℕ} (hn : 0 < n) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hprod : lucas m * lucas n = a^q) (p : Nat.Primes) :
    vp (lucas n) p ≤ E n p + 3 * vp n p + 2 * vp (max m 1) p +
        (if p.val = 2 then 2 else 0) + (if p.val = 3 then 1 else 0) := by
  have hnm : 0 ≤ vp (max m 1) p := by unfold vp; positivity
  have hnn : 0 ≤ vp n p := by unfold vp; positivity
  have he : 0 ≤ E n p := by unfold E vp; split <;> positivity
  by_cases h2 : p.val = 2
  · have ht : vp (lucas n) p ≤ 2 := by unfold vp; rw [h2]; exact_mod_cast val_two n
    rw [ite_eq_left h2, ite_eq_right (show p.val ≠ 3 by omega)]
    linarith
  rw [ite_eq_right h2]
  by_cases h3 : p.val = 3
  · have ht : vp (lucas n) p ≤ 1 + vp n p := by
      unfold vp; rw [h3]; exact_mod_cast val_three n hn
    rw [ite_eq_left h3]
    linarith
  rw [ite_eq_right h3]
  by_cases h5 : p.val = 5
  · have ht : vp (lucas n) p = 0 := by unfold vp; rw [h5, val_five]; simp
    linarith
  have hp : 7 ≤ p.val := by
    have h4 : p.val ≠ 4 := by have h := p.property; intro eq; rw [eq] at h; exact (by decide : ¬Nat.Prime 4) h
    have h6 : p.val ≠ 6 := by have h := p.property; intro eq; rw [eq] at h; exact (by decide : ¬Nat.Prime 6) h
    have := p.property.two_le
    omega
  by_cases hh : 3 ≤ padicValNat p.val (lucas n)
  · rw [E, ite_eq_left ⟨hp,hh⟩]
    linarith
  have hl : padicValNat p.val (lucas n) ≤ 2 := by omega
  have hv : vp (lucas n) p ≤ 2 := by unfold vp; exact_mod_cast hl
  by_cases hz : 0 < padicValNat p.val (lucas n)
  · rcases small_shared (p := p) hp hq hq3 hprod hz hl with h|h
    · have h1 : 1 ≤ vp (max m 1) p := by
        have h0 := p.property.factorization_pos_of_dvd (show max m 1 ≠ 0 by omega) h
        rw [Nat.factorization_def _ p.property] at h0
        unfold vp
        exact_mod_cast h0
      linarith
    · have h1 : 1 ≤ vp n p := by
        have h0 := p.property.factorization_pos_of_dvd hn.ne' h
        rw [Nat.factorization_def _ p.property] at h0
        unfold vp
        exact_mod_cast h0
      linarith
  · have ht : vp (lucas n) p = 0 := by
      unfold vp; rw [show padicValNat p.val (lucas n) = 0 by omega]; simp
    linarith

/-- No product of two Lucas numbers at distinct indices, the larger
    at least 1100, can be a power of odd prime exponent. -/
theorem no_large_odd_power (m n a q : ℕ) (hmn : m < n) (hn : 1100 ≤ n)
    (hq : q.Prime) (hq3 : 3 ≤ q) :
    lucas m * lucas n ≠ a^q := by
  intro hprod
  have hnp : 0 < n := by omega
  have he : HasPrimeSum (E n) (primeSum (E n)) := ⟨E_fin n, rfl⟩
  have ht := large_bound n hn he (E_spec n)
  have htwo : HasPrimeSum (fun p : Nat.Primes => if p.val = 2 then 2 else 0)
      (2*log 2) := by
    simpa only [Nat.cast_ofNat] using HasPrimeSum.single Nat.prime_two 2
  have hu := (((he.add ((vp_sum n).const_mul 3)).add
    ((vp_sum (max m 1)).const_mul 2)).add htwo).add HasPrimeSum.three
  have hd := sums_mono (vp_sum (lucas n)) hu (pointwise hnp hq hq3 hprod)
  have hle : log ((max m 1 : ℕ) : ℝ) ≤ log (n : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast (by omega : 0 < max m 1)
    · exact_mod_cast (by omega : max m 1 ≤ n)
  have h12 : log 24 = 3 * log 2 + log 3 := by
    rw [show (24 : ℝ) = 2^3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Nat.cast_ofNat]
  have hl : (0:ℝ) < lucas n := by exact_mod_cast lucas_pos n
  rw [Real.log_mul (by norm_num) hl.ne'] at ht
  linarith
#print axioms LucasSpectral.no_large_odd_power

#print axioms LucasSpectral.pointwise
end LucasSpectral
