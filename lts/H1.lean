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
import LucasSpectralLibrary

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

theorem OMA.solution : OMA.R_mo_485037_R2.H1 := by
  intro n hn x hx t ht ht2
  rcases hx with rfl|rfl
  · exact LucasSpectral.fib_escape n hn t ht ht2
  · rw [lucas_eq_spectral]
    exact LucasSpectral.escape n hn t ht ht2
