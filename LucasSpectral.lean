/-
Perfect powers among products of two Lucas numbers, Vincent M. Stark (2026).
AI-assisted Lean proof for MathOverflow 485037.
Checks the spectral step under explicit arithmetic hypotheses.
Uses the Beal library of OpenAI, locally built from Siddhartha Mahajan's port.
This file does not state or prove the full Lucas conjecture.
-/
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Numerics
import OAI.NumberTheory.Beal.Jets.Peel

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
namespace LucasSpectral

set_option autoImplicit false
set_option maxHeartbeats 900000

def loss (p : Nat.Primes) : ℝ :=
  (if p.val = 2 then 1 else 0) + (if p.val = 5 then 1/2 else 0)

def penalty (p : Nat.Primes) : ℝ :=
  loss p + (if p.val = 3 then 1/2 else 0)

def credit (b : Bool) : ℝ := if b then 0.54 else 0.24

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

lemma two_scores (b : Bool) :
    credit b ≤ Shape.score 4 (Shape.hex.weightLog b) 1 (2/3) := by
  cases b <;> simp only [credit, Shape.score, Shape.weightLog] <;> norm_num <;> beal_num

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

def Test (p : Nat.Primes) (m : ℝ) (x : Bool → PadicAlgCl p.val) : Prop :=
  (m = 0 ∧ ∀ i, JExact (x i) 0 (-loss p)) ∨
  (7 ≤ p.val ∧ 3 ≤ m ∧ ∃ b : Bool,
    JBound (x true - Shape.ε b) m (m - 1) ∧
    JBound (x false - Shape.ε (!b)) m (m - 1))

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

lemma numerical :
    log 2 + Shape.hex.delta + max 0 (log (3*4/2) + budget 4)
      + (1 * log 2 + 1/2 * log 5 + 1/2 * log 3) ≤ 6 := by
  simp only [Shape.delta, Shape.e, budget]
  beal_num

theorem comparison : Global Shape.Local :=
  global_of_spectral @Spectral.inequality Cyclic.localBridge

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

def ram (p : Nat.Primes) : ℝ := if p.val = 5 then 1/2 else 0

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
def signed (a : Qbar) (i : Bool) : Qbar := if i then a else -a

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
def orbit (z : Qbar) : Finset Qbar := {z, -z, z⁻¹, -z⁻¹}

lemma in_orbit (x z : Qbar) :
    x ∈ orbit z ↔ x^2 = z^2 ∨ x^2 = (z⁻¹)^2 := by
  classical
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg, or_assoc]

lemma orbit_size (z : Qbar) : (orbit z).card ≤ 4 := by
  classical
  unfold orbit
  exact (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp))))))

lemma inv_mem {z t : Qbar} (ht : t ∈ orbit z) : t⁻¹ ∈ orbit z := by
  rw [in_orbit] at ht ⊢
  rcases ht with h|h
  · right; rw [inv_pow, h, inv_pow]
  · left; rw [inv_pow, h, inv_pow, inv_inv]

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
/-- Same recursion as in OMA.S_mo_485037. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n+1) + lucas n

lemma lucas_trace (α β : Qbar) (ha : α^2 = α+1) (hb : β^2 = β+1)
    (htr : α+β=1) (n : ℕ) : (lucas n : Qbar) = α^n + β^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas, htr]
  | more n h0 h1 =>
    rw [lucas, Nat.cast_add, h1, h0, pow_add α n 2, pow_add β n 2, ha, hb]
    ring

lemma lucas_lower (n : ℕ) : (3/2:ℝ)^n ≤ 2 * lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => norm_num [lucas]
  | more n h0 h1 =>
    rw [lucas, Nat.cast_add, pow_add]
    rw [pow_succ] at h1
    linarith [show (0:ℝ) ≤ (3/2:ℝ)^n by positivity]

lemma log_lower (n : ℕ) :
    0.4 * n ≤ log (2 * lucas n) := by
  have h := Real.log_le_log (by positivity) (lucas_lower n)
  rw [Real.log_pow] at h
  have hr : (0.4:ℝ) ≤ log (3/2) := by beal_num
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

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

#print axioms LucasSpectral.large_bound
#print axioms LucasSpectral.trace_bound
#print axioms LucasSpectral.lucas_estimate
#print axioms LucasSpectral.local_from_identities

#print axioms LucasSpectral.upper
#print axioms LucasSpectral.active_of_square
#print axioms LucasSpectral.comparison
#print axioms LucasSpectral.use_test
#print axioms LucasSpectral.numerical
end LucasSpectral
