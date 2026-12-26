module

public import Weird470.Elementary
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Analysis.PSeries

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary

/-- A first Mertens estimate via the factorization of n!. -/

lemma primes_le_filter (n : ℕ) :
    (Icc 1 n).filter Nat.Prime = n.primesLE := by
  ext p
  rw [mem_filter,mem_Icc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩

lemma factorial_identity (n : ℕ) :
    Real.log (n.factorial:ℝ) =
    ∑ p ∈ n.primesLE, (n.factorial.factorization p:ℝ)*log (p:ℝ) := by
  have h := Nat.prod_factorization_pow_eq_self n.factorial_ne_zero
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  have hp : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩, fun h =>
      ⟨h.2,h.2.dvd_factorial.mpr h.1,n.factorial_ne_zero⟩⟩
  rw [hp] at h
  have h' := congrArg (fun k : ℕ => log (k:ℝ)) h.symm
  simpa only [Nat.cast_prod,Nat.cast_pow, log_prod (fun p hp => pow_ne_zero _
      (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero)),log_pow] using h'

lemma log_factorial_bounds {n : ℕ} (h : 0 < n) :
    (n:ℝ) * log (n:ℝ) - n ≤ log (n.factorial:ℝ) ∧
    log (n.factorial:ℝ) ≤ (n:ℝ) * log (n:ℝ) := by
  have hn := n.factorial_pos
  have h1 := log_le_log (by positivity) (pow_div_factorial_le_exp (n:ℝ) (by positivity) n)
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,log_pow] at h1
  have h2 := log_le_log (by positivity : (0:ℝ)<n.factorial)
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rw [log_pow] at h2
  exact ⟨by linarith only [h1], h2⟩

lemma prime_factorial_bounds {n p : ℕ} (hp : p.Prime) :
    (n:ℝ)/p ≤ (n.factorial.factorization p:ℝ)+1 ∧
    (n.factorial.factorization p:ℝ) ≤ (n:ℝ)/(p-1:ℝ) := by
  have hp0 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hlu : n/p ≤ (n.factorial.factorization p) := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < (Nat.log p n).succ+1 by omega)]
    simpa using single_le_sum (f := fun i => n / p^i) (s := Ico 1 ((Nat.log p n).succ+1))
      (fun i _ => Nat.zero_le _) (show 1 ∈ Ico 1 ((Nat.log p n).succ+1) from
        mem_Ico.mpr ⟨le_rfl,by omega⟩)
  constructor
  · rw [div_le_iff₀ (by linarith)]
    have h := Nat.lt_mul_div_succ n hp.pos
    rw [mul_comm] at h
    exact_mod_cast (h.le.trans (Nat.mul_le_mul_right p (Nat.succ_le_succ hlu)))
  · rw [le_div_iff₀ (by linarith),mul_comm, ← Nat.cast_one (R:=ℝ),← Nat.cast_sub hp.pos]
    exact_mod_cast (Nat.sub_one_mul_factorization_factorial (n:=n) hp).trans_le (Nat.sub_le _ _)

private lemma power_error {p : ℕ} (hp : p.Prime) :
    log (p:ℝ)/((p:ℝ)-1) ≤ log (p:ℝ)/p + 4*(p:ℝ)^((-3:ℝ)/2) := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith only [ht]
  have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith only [ht]
  have hl := log_le_rpow_div hp0.le (by norm_num : (0:ℝ)<1/2)
  have he : (p:ℝ)^((1:ℝ)/2) = (p:ℝ)^((-3:ℝ)/2)*(p:ℝ)^2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hp0]
    norm_num
  apply sub_le_iff_le_add'.mp
  rw [show log (p:ℝ)/(p-1:ℝ) - log (p:ℝ)/p =
    log (p:ℝ)/((p:ℝ)*((p:ℝ)-1)) by field_simp; ring]
  rw [div_le_iff₀ (by positivity)]
  apply hl.trans
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left (show (p:ℝ) ≤ p*(p-1:ℝ) by nlinarith)
    (by positivity : 0 ≤ (p:ℝ)^((-3:ℝ)/2))]

def errorConst : ℝ := ∑' n : ℕ, (n:ℝ)^((-3:ℝ)/2)

theorem prime_reciprocal_upper (n : ℕ) :
    (∑ p ∈ n.primesLE, log (p:ℝ)/((p:ℝ)-1)) ≤
      (∑ p ∈ n.primesLE, log (p:ℝ)/p) + 4*errorConst := by
  have hsum : Summable (fun n : ℕ => (n:ℝ)^((-3:ℝ)/2)) := Real.summable_nat_rpow.mpr (by norm_num)
  have h : (∑ p ∈ n.primesLE, (p:ℝ)^((-3:ℝ)/2)) ≤ errorConst :=
    hsum.sum_le_tsum _ (fun _ _ => by positivity)
  refine (sum_le_sum (fun p hp => power_error (Nat.mem_primesLE.mp hp).2)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  gcongr

theorem reciprocal_upper {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ n.primesLE, log (p:ℝ)/p) ≤ log (n:ℝ)+3 := by
  have hn0 : (0:ℝ) < n := by positivity
  have h :
      (n:ℝ)*(∑ p ∈ n.primesLE, log (p:ℝ)/p) ≤ log (n.factorial:ℝ)+Chebyshev.theta n := by
    rw [factorial_identity,Chebyshev.theta_eq_sum_primesLE_log, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hq := (Nat.mem_primesLE.mp hp).2
    have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hq.one_lt.le)
    rw [← add_one_mul,mul_div_left_comm, mul_comm (log (p:ℝ))]
    exact mul_le_mul_of_nonneg_right (prime_factorial_bounds hq).1 hl
  have ht := Chebyshev.theta_le_log4_mul_x hn0.le
  have hl : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  apply le_of_mul_le_mul_left _ hn0
  linarith only [h,ht,(log_factorial_bounds hn).2,mul_le_mul_of_nonneg_right hl hn0.le]

theorem reciprocal_lower {n : ℕ} (hn : 1 ≤ n) :
    log (n:ℝ) ≤ (∑ p ∈ n.primesLE, log (p:ℝ)/p) + (1+4*errorConst) := by
  have hn0 : (0:ℝ) < n := by positivity
  have h : log (n.factorial:ℝ) ≤ (n:ℝ)*(∑ p ∈ n.primesLE, log (p:ℝ)/((p:ℝ)-1)) := by
    rw [factorial_identity,mul_sum]
    apply sum_le_sum
    intro p hp
    have hq := (Nat.mem_primesLE.mp hp).2
    have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hq.one_lt.le)
    rw [mul_div_left_comm, mul_comm (log (p:ℝ))]
    exact mul_le_mul_of_nonneg_right (prime_factorial_bounds hq).2 hl
  apply le_of_mul_le_mul_left _ hn0
  linarith only [h,(log_factorial_bounds hn).1,mul_le_mul_of_nonneg_left
    (prime_reciprocal_upper n) hn0.le]

theorem mertens :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    |(∑ p ∈ Icc 1 n with p.Prime, log (p:ℝ)/p) - log (n:ℝ)| ≤ C := by
  have he : 0 ≤ errorConst := tsum_nonneg fun _ => by positivity
  refine ⟨3+4*errorConst,by linarith,fun n hn => ?_⟩
  rw [primes_le_filter, abs_le]
  constructor
  · linarith only [reciprocal_lower hn]
  · linarith only [reciprocal_upper hn,he]


end Erdos470.Elementary
end
