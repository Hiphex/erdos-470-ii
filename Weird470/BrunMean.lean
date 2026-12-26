module

public import Weird470.Brun

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Brun

variable {P Q S T : Finset ℕ} {p z L : ℕ} {x : ℕ → ℝ}

variable {u v u₁ v₁ : Coeff} {A C : ℝ}

def primeSet (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p
def reci (p : ℕ) : ℝ := 1/p
def mean (P : Finset ℕ) (c : Coeff) : ℝ := ev P c reci
def density (P : Finset ℕ) : ℝ := aim P reci
def level (A : ℝ) (L : ℕ) := exp (-A*L)
def controlled (P : Finset ℕ) : Prop := (∑ p ∈ P, reci p) ≤ 16
def small (P : Finset ℕ) (v : Coeff) (A : ℝ) (L : ℕ) :=
  mean P v ≤ level A L * density P
def highBlock (z : ℕ) := z.primesLE \ z.sqrt.primesLE

lemma primeSet.sub (h : primeSet P) (hq : Q ⊆ P) : primeSet Q := fun p hp => h p (hq hp)

lemma primeSet.reach (h : primeSet P) : reach P reci := by
  intro p hp
  have hx : 1 ≤ (p:ℝ) := by exact_mod_cast (h p hp).one_lt.le
  unfold reci
  exact ⟨by positivity,(div_le_self (by norm_num) hx)⟩

lemma primeSet.nonneg (h : primeSet P) : 0 ≤ density P := aim_nonneg h.reach

lemma primeSet.positive (h : primeSet P) : 0 < density P := by
  apply prod_pos
  intro p hp
  have hx : 1 < (p:ℝ) := by exact_mod_cast (h p hp).one_lt
  rw [reci, sub_pos, div_lt_iff₀ (by positivity)]
  simpa using hx

lemma density_union (h : Disjoint P Q) : density (P ∪ Q) = density P * density Q := prod_union h

lemma mean_union (h : Disjoint P Q) (u v : Coeff) :
    mean (P ∪ Q) (tensor P Q u v) = mean P u * mean Q v := ev_tensor h _ _ _

lemma high_primes (z : ℕ) : primeSet (highBlock z) :=
  fun _ hp => (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2

lemma controlled_high (hz : 2 ≤ z) : controlled (highBlock z) := by
  have hz0 : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hlog : 1/2 ≤ log (z:ℝ) := by
    apply le_trans _ (log_le_log (by norm_num) hz0)
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have h : log (z:ℝ) * (∑ p ∈ highBlock z, reci p) ≤
      2 * ∑ p ∈ z.primesLE, log (p:ℝ)/p := by
    rw [mul_sum,mul_sum]
    apply le_trans (b := ∑ p ∈ highBlock z, 2*(log (p:ℝ)/p))
    · apply sum_le_sum
      intro p hp
      have hp' := high_primes z p hp
      have hp0 := hp'.pos
      have hgt : z.sqrt < p :=
        lt_of_not_ge (fun hl => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hl,hp'⟩))
      have hpp : (z:ℝ) < (p:ℝ)^2 := by rw [sq]; exact_mod_cast Nat.sqrt_lt.mp hgt
      have hf := log_le_log (by positivity) hpp.le
      rw [log_pow,Nat.cast_ofNat] at hf
      rw [reci, ← mul_div_assoc, mul_one, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hf (by positivity)
    · apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro p hp _
      have hl : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
      exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg hl) (by positivity))
  unfold controlled
  apply le_of_mul_le_mul_left _ (by linarith : 0 < log (z:ℝ))
  linarith only [h,hlog,reciprocal_upper (n:=z) (by omega)]

lemma small_log {p : ℕ} (hp : p.Prime) : exp (-2*reci p) ≤ 1-reci p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have h0 : 0 ≤ reci p := by unfold reci; positivity
  have h1 : reci p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
  have h2 : 0 < 1-reci p := by linarith
  rw [← le_log_iff_exp_le h2]
  apply le_trans _ (one_sub_inv_le_log_of_pos h2)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ h2]
  nlinarith only [h0,h1]

lemma density_lower (hp : primeSet P) (hc : controlled P) : exp (-32) ≤ density P := by
  apply le_trans _ (prod_le_prod₀ (s:=P) (f:=fun p => exp (-2*reci p))
    (fun _ _ => (exp_pos _).le) (fun p h => small_log (hp p h)))
  rw [← exp_sum,← mul_sum, exp_le_exp]
  unfold controlled at hc
  linarith

lemma prod_exponential (hc : controlled P) (A : ℝ) :
    (∏ p ∈ P, (1+exp A * reci p)) ≤ exp (16*exp A) := by
  have h : ∀ p, 0 ≤ exp A * reci p := by intro p; unfold reci; positivity
  refine (prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (h i))
    (fun i _ => (add_comm _ _).trans_le (Real.add_one_le_exp (exp A * reci i)))).trans ?_
  rw [← exp_sum,← mul_sum, exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_right hc (exp_pos _).le

lemma slice_exp (hc : controlled P) (k : ℕ) (A : ℝ) :
    mean P (slice k) ≤ exp (16*exp A - A*k) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (prod_exponential hc A)
  rw [prod_one_add]
  unfold mean ev
  rw [sum_mul]
  apply sum_le_sum
  intro S _
  rw [prod_mul_distrib,prod_const, ← exp_nat_mul]
  by_cases h : S.card = k
  · rw [slice,ite_eq_left h, h, one_mul, mul_comm A]
    exact le_of_eq (mul_comm _ _)
  · rw [slice,ite_eq_right h,zero_mul,zero_mul]
    exact mul_nonneg (exp_pos _).le (prod_nonneg (fun i _ => by unfold reci; positivity))

lemma tight_slice (hp : primeSet P) (hc : controlled P)
    (hA : 1 ≤ A) (hL : 40+16*exp A ≤ L) :
    mean P (slice (2*L+1)) ≤ level A L/8 * density P := by
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have h1 : 8 ≤ exp 8 := by linarith [Real.add_one_le_exp 8]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
  apply (mul_le_mul (slice_exp hc (2*L+1) A) h1 (by norm_num) (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (density_lower hp hc)
    (by unfold level; positivity))
  rw [level,← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith only [hL,hA',mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α:=ℝ) L)]

lemma level_pos (A : ℝ) (L : ℕ) : 0 < level A L := exp_pos _

lemma level_one (hA : 1 ≤ A) (L : ℕ) : level A L ≤ 1 := by
  have ha : 0 ≤ A := zero_le_one.trans hA
  rw [level,exp_le_one_iff,neg_mul]
  exact neg_nonpos.mpr (by positivity)

lemma level_next (hA : 1 ≤ A) (L : ℕ) : level A (L+1) ≤ level A L/2 := by
  rw [level,level,Nat.cast_add,Nat.cast_one,mul_add, mul_one,neg_mul,← sub_eq_add_neg,exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith [add_one_le_exp A])

lemma Bracket.bounds (h : Bracket P u v) (hp : primeSet P) :
    density P ≤ mean P u ∧ mean P u ≤ density P + mean P v ∧ 0 ≤ mean P v := by
  obtain ⟨ha,hb⟩ := h.encloses reci hp.reach
  exact ⟨ha,by unfold mean density; linarith, (sub_nonneg.mpr ha).trans hb⟩

lemma small.join (hp : primeSet P) (hq : primeSet Q) (h : Disjoint P Q)
    (hb : Bracket P u v) (hb' : Bracket Q u₁ v₁)
    (hA : 1 ≤ A) (h₁ : mean P v ≤ level A L/8*density P) (h₂ : small Q v₁ A (L+1)) :
    small (P ∪ Q) (defect P Q u v u₁ v₁) A L := by
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (level_next hA _) hq.nonneg)
  obtain ⟨hp₁,hp₂,hp₃⟩ := hb.bounds hp
  obtain ⟨hq₁,hq₂,hq₃⟩ := hb'.bounds hq
  have ht := level_pos A L
  have hP := hp.nonneg
  have hQ := hq.nonneg
  have h₄ := hp₂.trans (add_le_add le_rfl h₁)
  have h₅ := hq₂.trans (add_le_add le_rfl h₃)
  unfold small
  rw [density_union h,mean,ev_defect h]
  apply (add_le_add (mul_le_mul h₁ h₅ (hQ.trans hq₁) (by positivity))
    (mul_le_mul h₄ h₃ hq₃ (by positivity))).trans
  nlinarith only [mul_le_mul_of_nonneg_right (level_one hA L)
      (by positivity : 0 ≤ level A L*density P*density Q),
    show 0 ≤ level A L*density P*density Q by positivity]


end Brun
end Erdos470.Elementary
end
