module

public import Weird470.RoughFactors
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

open Filter Real Finset
open scoped ArithmeticFunction
noncomputable section
namespace Erdos470.Elementary
namespace DLog

variable {z n k N : ℕ} {f g : ArithmeticFunction ℝ}

/-- Multiplication of coefficients by log n acts as a derivation on convolution. -/
def deriv (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n * f n, by simp⟩

@[simp] lemma deriv_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    deriv f n = log n * f n := rfl

lemma deriv_mul (f g : ArithmeticFunction ℝ) :
    deriv (f*g) = deriv f * g + f * deriv g := by
  ext n
  rw [deriv_apply,ArithmeticFunction.add_apply]
  simp only [ArithmeticFunction.mul_apply,deriv_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1,Nat.cast_mul,Real.log_mul
    (by exact_mod_cast h₁) (by exact_mod_cast h₂)]
  ring

lemma deriv_pow (f : ArithmeticFunction ℝ) (k : ℕ) :
    deriv (f^(k+1)) = ((k:ℝ)+1) • (deriv f * f^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),deriv_mul,ih,smul_mul_assoc,mul_assoc,← pow_succ,mul_comm _ (deriv f)]
    push_cast
    simp only [add_smul,one_smul]

def term (z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if 1 < n then rho z n else 0,by simp⟩
def main (z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => rho z n * ArithmeticFunction.vonMangoldt n,by simp⟩

@[simp] lemma term_apply (z n : ℕ) : term z n = if 1 < n then rho z n else 0 := rfl
@[simp] lemma main_apply (z n : ℕ) :
    main z n = rho z n * ArithmeticFunction.vonMangoldt n := rfl

lemma one_add_term (z : ℕ) (hn : n ≠ 0) : (1 + term z) n = rho z n := by
  by_cases h : n = 1
  · simp [h,rho,rough_one]
  · simp [h,show 1 < n by omega]

lemma rho_mul (z a b : ℕ) : rho z (a*b) = rho z a * rho z b := by
  have h : Rough z (a*b) ↔ Rough z a ∧ Rough z b :=
    ⟨fun hx => ⟨hx.of_dvd (dvd_mul_right _ _),hx.of_dvd (dvd_mul_left _ _)⟩,
      fun hx => hx.1.mul hx.2⟩
  classical
  by_cases ha : Rough z a <;> by_cases hb : Rough z b <;> simp [rho,h,ha,hb]

lemma deriv_term (z : ℕ) : deriv (term z) = main z * (1 + term z) := by
  ext n
  have he : deriv (term z) n = rho z n * Real.log n := by
    by_cases h : 1 < n
    · simp [h,mul_comm]
    · interval_cases n <;> simp
  rw [he,← ArithmeticFunction.vonMangoldt_sum, ArithmeticFunction.mul_apply,mul_sum]
  rw [Nat.sum_divisorsAntidiagonal fun a b =>
    main z a * (1 + term z) b]
  refine sum_congr rfl ?_
  intro a ha
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp ha
  have h₁ : n/a ≠ 0 := fun h => hn (by rw [← Nat.mul_div_cancel' hd,h,mul_zero])
  rw [one_add_term z h₁,main_apply]
  conv_lhs => lhs; rw [← Nat.mul_div_cancel' hd, rho_mul]
  ring

def coeff (k : ℕ) := (-1:ℝ)^k / (k+1:ℝ)
def expansion (z k n : ℕ) := ∑ j ∈ range k, coeff j * (term z ^ (j+1)) n

lemma recurrence (z k n : ℕ) :
    log (n:ℝ) * (term z ^ (k+1)) n =
      ((k:ℝ)+1) * ((main z * term z ^ k) n + (main z * term z ^ (k+1)) n) := by
  rw [← deriv_apply,deriv_pow,deriv_term]
  have he : main z * (1 + term z) * term z ^ k =
      main z * term z ^ k + main z * term z ^ (k+1) := by ring
  rw [he,ArithmeticFunction.smul_map,ArithmeticFunction.add_apply,smul_eq_mul]

lemma telescoping (z k n : ℕ) :
    log (n:ℝ) * expansion z k n =
      main z n - (-1:ℝ)^k * (main z * term z ^ k) n := by
  induction k with
  | zero => simp [expansion]
  | succ k ih =>
    rw [expansion,sum_range_succ,mul_add,← expansion,ih,
      mul_left_comm (log _) (coeff k),recurrence,coeff,pow_succ (-1:ℝ) k]
    field_simp
    ring

lemma term_small (h : n < z+1) : term z n = 0 := by
  rw [term_apply]
  split
  · rename_i h1
    have hn : ¬Rough z n := by
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1.ne'
      have hl := Nat.le_of_dvd (by omega : 0 < n) hd
      exact fun ir => ir p hp (by omega) hd
    exact ite_eq_right hn
  · rfl

lemma left_cut (f : ArithmeticFunction ℝ) (h : n < (z+1)^k) :
    (f * term z ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    simp [show n = 0 by omega]
  | succ k ih =>
    rw [pow_succ,← mul_assoc,ArithmeticFunction.mul_apply]
    refine sum_eq_zero ?_
    intro x hx
    by_cases h' : x.2 < z+1
    · rw [term_small h',mul_zero]
    have hh := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hsmall : x.1 < (z+1)^k := by
      by_contra! h1
      rw [pow_succ,← hh] at h
      exact h.not_ge (Nat.mul_le_mul h1 (by omega))
    rw [ih hsmall,zero_mul]

theorem identity (h : n < (z+1)^k) :
    log (n:ℝ) * expansion z k n = rho z n * ArithmeticFunction.vonMangoldt n := by
  rw [telescoping,left_cut _ h,mul_zero,sub_zero,main_apply]

theorem formula (h : n < (z+1)^k) (hn : 1 < n) :
    expansion z k n = rho z n * ArithmeticFunction.vonMangoldt n / log (n:ℝ) := by
  have hp := Real.log_pos (show (1:ℝ)<n by exact_mod_cast hn)
  rw [eq_div_iff hp.ne',mul_comm,identity h]


end DLog
end Erdos470.Elementary
end
