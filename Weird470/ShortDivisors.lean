module

public import Weird470.ShortTarget
public import Weird470.TransferCost
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}


/-- For a fixed positive exponent the divisor count is bounded by a constant
times the corresponding power. Only a qualitative form is used. -/
theorem divisor_growth {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^t := by
  obtain ⟨m,hm⟩ := (ev_pow ht 2).exists_forall_of_atTop
  let B := max 1 (1/(log 2 * t))
  have hb : 1 ≤ B := le_max_left _ _
  have hp (p j : ℕ) (h : p.Prime) :
      (j:ℝ)+1 ≤ (if p < m then B else 1) * ((p:ℝ)^j)^t := by
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
    split
    · rw [rpow_def_of_pos (by positivity),log_pow]
      have hh : 0 < log 2 * t := mul_pos (log_pos (by norm_num)) ht
      have h₁ : 1 ≤ B * (log 2 * t) := (div_le_iff₀ hh).mp (le_max_right _ _)
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (log_le_log (by norm_num) h₂) ht.le) (by positivity : 0 ≤ B))
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (j * log (p:ℝ) * t)) (by positivity : 0 ≤ B))
      linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) j),hb]
    · rename_i hg
      rw [one_mul,← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity)]
      apply le_trans _ (pow_le_pow_left₀ (by norm_num) (hm p (not_lt.mp hg)) j)
      exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  refine ⟨B^m,one_le_pow₀ hb,?_⟩
  intro n hn
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  have hprod' : ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p = (n:ℝ) := by
    exact_mod_cast hprod
  rw [Nat.card_divisors (by omega : n ≠ 0),Nat.cast_prod]
  simp only [Nat.cast_succ]
  apply (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun p hp' => hp p (n.factorization p) (Nat.prime_of_mem_primeFactors hp'))).trans
  rw [prod_mul_distrib,Real.finsetProd_rpow _ _ (by intros; positivity),hprod',← prod_filter,prod_const]
  have hc : (n.primeFactors.filter (· < m)).card ≤ m := by
    simpa using (card_le_card (show n.primeFactors.filter (· < m) ⊆ range m from
      fun i hi => mem_range.mpr (mem_filter.mp hi).2))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hc) (by positivity)

def ruler (X : ℕ) := (X:ℝ)^(0.001:ℝ)
def upto (X : ℕ) := ⌊(X:ℝ)^(0.62:ℝ)⌋₊

lemma ruler_pow (X j : ℕ) : (ruler X)^j = (X:ℝ)^(0.001*j:ℝ) :=
  pow_cast (by positivity) _

lemma ruler_full (X : ℕ) : ruler X ^ 1000 = (X:ℝ) := by
  rw [ruler_pow]
  norm_num

lemma ruler_level (X : ℕ) : (upto X:ℝ) ≤ ruler X ^ 620 := by
  rw [ruler_pow,show (0.001:ℝ)*((620:ℕ):ℝ) = 0.62 by norm_num]
  exact Nat.floor_le (by positivity)

lemma ruler_tau :
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ Icc 1 (upto X), (q.divisors.card:ℝ) ≤ ruler X := by
  obtain ⟨C,hC,ht⟩ := divisor_growth (by norm_num : (0:ℝ)<0.001)
  filter_upwards [ev_smaller (by norm_num : (0.00062:ℝ)<0.001) C] with X hX
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  refine (ht q h₁).trans (le_trans ?_ hX)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) q)
    ((Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(0.62:ℝ))))
    (by norm_num : (0:ℝ) ≤ 0.001)
  rwa [← Real.rpow_mul (by positivity),show (0.62:ℝ)*0.001 = 0.00062 by norm_num] at hh

lemma harmonic_upper (n : ℕ) :
    (∑ j ∈ Icc 1 n, (j:ℝ)⁻¹) ≤ 1+log (n:ℝ) := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

structure Grid (X : ℕ) (s : ℝ) : Prop where
  large : 10000 ≤ s
  full : s^1000 = (X:ℝ)
  level : (upto X:ℝ) ≤ s^620
  harmonic : ∀ N : ℕ, (N:ℝ) ≤ X → (∑ i ∈ Icc 1 N, (i:ℝ)⁻¹) ≤ s
  tau : ∀ q ∈ Icc 1 (upto X), (q.divisors.card:ℝ) ≤ s
  base : 1 < (X:ℝ)
  logs : log (X:ℝ) ≤ s

lemma ev_grid : ∀ᶠ X : ℕ in atTop, Grid X (ruler X) := by
  filter_upwards [ev_pow (by norm_num : (0:ℝ)<0.001) 10000,
    ev_log_pow (by norm_num : (0:ℝ)<0.0005),
    ev_smaller (by norm_num : (0.0005:ℝ)<0.001) 2,
    ruler_tau,ev_pow_one,ev_log_pow (by norm_num : (0:ℝ)<0.001)]
    with X hs hw hh ht hX hh'
  refine ⟨hs,ruler_full X,ruler_level X,?_,ht,hX,hh'⟩
  intro N hn
  by_cases hN : N = 0
  · simpa [hN,ruler] using (by linarith only [hs] : (0:ℝ) ≤ (X:ℝ)^(0.001:ℝ))
  refine (harmonic_upper N).trans ?_
  have h₁ := (log_le_log (by positivity) hn).trans hw
  unfold ruler
  linarith only [h₁,hh,hs]

lemma Grid.one (g : Grid X s) : 1 ≤ s := by linarith [g.large]
lemma Grid.pos (g : Grid X s) : 0 < s := zero_lt_one.trans_le g.one

lemma Grid.low (g : Grid X s) (h : LocalRange X H u v e) : s^665 ≤ H := by
  have he : s = ruler X := by
    apply (pow_left_inj₀ g.pos.le (by unfold ruler; positivity) (by decide : 1000 ≠ 0)).mp
    rw [g.full,ruler_full]
  rw [he,ruler_pow,show (0.001:ℝ)*((665:ℕ):ℝ) = 0.665 by norm_num]
  exact h.lower

lemma Grid.high (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e) :
    (H:ℝ) ≤ s^667 := by
  have hs : s = ruler X := by
    apply (pow_left_inj₀ g.pos.le (by unfold ruler; positivity) (by decide : 1000 ≠ 0)).mp
    rw [g.full,ruler_full]
  rw [hs,ruler_pow]
  apply h.upper.trans
  apply Real.rpow_le_rpow_of_exponent_le g.base.le
  push_cast
  linarith

end Transfer
end Erdos470.Elementary
end
