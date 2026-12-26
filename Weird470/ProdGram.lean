module

public import Weird470.ProdDefs

/-!
# A finite weighted Gram inequality

This is the Cauchy step shared by the two large-value bounds in §4.
Neither the functions nor their coefficients need be nonzero.
-/

@[expose] public section

open Finset Real
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {ι ν : Type}

private def alignPhase (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

private theorem alignPhase_mul (z : ℂ) : alignPhase z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h, alignPhase]
  have h₁ := norm_ne_zero_iff.mpr h
  have h₂ : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁
  rw [alignPhase, div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj',
    div_eq_iff h₂, pow_two]

private theorem norm_alignPhase_le (z : ℂ) : ‖alignPhase z‖ ≤ 1 := by
  rw [alignPhase, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  by_cases h : z = 0
  · simp [h]
  · exact (div_self (norm_ne_zero_iff.mpr h)).le

private theorem weighted_cauchy_sq (J : Finset ν) (a w : ν → ℂ) (c b : ν → ℝ)
    (hc : ∀ n ∈ J, 0 ≤ c n) (hb : ∀ n ∈ J, 0 ≤ b n)
    (ha : ∀ n ∈ J, ‖a n‖ ^ 2 ≤ c n * b n) :
    ‖∑ n ∈ J, a n * w n‖ ^ 2 ≤ (∑ n ∈ J, c n) * ∑ n ∈ J, b n * ‖w n‖ ^ 2 := by
  have hle : ‖∑ n ∈ J, a n * w n‖ ≤ ∑ n ∈ J, √(c n) * (√(b n) * ‖w n‖) := by
    apply norm_sum_le_of_le
    intro n hn
    rw [norm_mul, ← mul_assoc, ← Real.sqrt_mul (hc _ hn)]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (ha n hn)) (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
  apply (sum_mul_sq_le_sq_mul_sq J (fun n => √(c n)) (fun n => √(b n) * ‖w n‖)).trans_eq
  congr 1
  · exact sum_congr rfl fun i hi => Real.sq_sqrt (hc i hi)
  · exact sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hb i hi)]

/-- The quadratic form of the Gram matrix, with the auxiliary phases written out. -/
theorem weighted_gram_expand (S : Finset ι) (J : Finset ν) (F : ι → ν → ℂ)
    (w : ι → ℂ) (b : ν → ℝ) :
    ((∑ n ∈ J, b n * ‖∑ i ∈ S, w i * F i n‖^2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (w i * conj (w j)) *
        ∑ n ∈ J, (b n : ℂ) * (F i n * conj (F j n)) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
    map_sum, map_mul, sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro n _
  ring

private theorem weighted_gram_le (S : Finset ι) (J : Finset ν) (F : ι → ν → ℂ)
    (w : ι → ℂ) (b : ν → ℝ) (hw : ∀ i, ‖w i‖ ≤ 1) (hb : ∀ n ∈ J, 0 ≤ b n) :
    (∑ n ∈ J, b n * ‖∑ i ∈ S, w i * F i n‖^2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖∑ n ∈ J, (b n : ℂ) * (F i n * conj (F j n))‖ := by
  have h₀ : 0 ≤ ∑ n ∈ J, b n * ‖∑ i ∈ S, w i * F i n‖^2 :=
    sum_nonneg fun n hn => mul_nonneg (hb n hn) (sq_nonneg _)
  rw [← abs_of_nonneg h₀, ← Real.norm_eq_abs, ← Complex.norm_real, weighted_gram_expand]
  apply norm_sum_le_of_le
  intro i _
  apply norm_sum_le_of_le
  intro j _
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (hw j))

/-- A finite weighted large-value inequality via Cauchy and the Gram matrix. -/
theorem prod_gram_le (S : Finset ι) (J : Finset ν) (F : ι → ν → ℂ) (a : ν → ℂ)
    (c b : ν → ℝ) (R : ℝ) (hR : 0 ≤ R) (hc : ∀ n ∈ J, 0 ≤ c n)
    (hb : ∀ n ∈ J, 0 ≤ b n) (ha : ∀ n ∈ J, ‖a n‖^2 ≤ c n * b n)
    (h : ∀ i ∈ S, R ≤ ‖∑ n ∈ J, a n * F i n‖) :
    R^2 * (S.card:ℝ)^2 ≤ (∑ n ∈ J, c n) *
      ∑ i ∈ S, ∑ j ∈ S, ‖∑ n ∈ J, (b n:ℂ) * (F i n * conj (F j n))‖ := by
  let z i := ∑ n ∈ J, a n * F i n
  let w i := alignPhase (z i)
  let W n := ∑ i ∈ S, w i * F i n
  have hid : ∑ n ∈ J, a n * W n = ((∑ i ∈ S, ‖z i‖ : ℝ) : ℂ) := by
    simp_rw [W, Finset.mul_sum]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [← alignPhase_mul (z i)]
    change _ = w i * (∑ n ∈ J, a n * F i n)
    rw [Finset.mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have h₁ : R * S.card ≤ ‖∑ n ∈ J, a n * W n‖ := by
    rw [hid, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), mul_comm]
    simpa using (sum_le_sum h)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h₁ _).trans
    ((weighted_cauchy_sq J a W c b hc hb ha).trans
      (mul_le_mul_of_nonneg_left
        (weighted_gram_le S J F w b (fun _ => norm_alignPhase_le _) hb)
        (sum_nonneg hc)))

end Erdos470.Elementary
end
