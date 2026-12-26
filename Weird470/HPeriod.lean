module

public import Weird470.HDivisor

/-!
# Means of divisor sums with a periodic multiplier

A prefix has bounded discrepancy. Nonnegativity of the unmodulated weights
then gives the required bound on the complex mean.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def periodMean (q : ℕ) (ξ : ℕ → ℂ) : ℂ := (∑ i ∈ range q, ξ i) / q
def sieveMean (q R : ℕ) (c : ℕ → ℝ) (ξ : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 R, (c d:ℂ) * (periodMean q (fun i => ξ (d*i)) / d)

variable {q R : ℕ} {ξ : ℕ → ℂ} {c : ℕ → ℝ} {N T : ℝ}

theorem Twist.range_norm (h : Twist q ξ) (m : ℕ) :
    ‖∑ i ∈ range m, ξ i‖ ≤ m := by
  simpa only [sum_const, nsmul_eq_mul, card_range, mul_one] using
    (norm_sum_le_of_le (range m) (fun i _ => h.bound i))

theorem Twist.mean_norm (h : Twist q ξ) (hq : 0 < q) : ‖periodMean q ξ‖ ≤ 1 := by
  rw [periodMean, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
  exact h.range_norm q

theorem Twist.period_range (h : Twist q ξ) (hq : 0 < q) (m : ℕ) :
    ‖(∑ i ∈ range m, ξ i) - m * periodMean q ξ‖ ≤ 2 * (q:ℝ) := by
  have hp : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have he : (q:ℂ)*periodMean q ξ = ∑ i ∈ range q, ξ i := by
    rw [periodMean,mul_div_cancel₀ _ hp]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < q
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, two_mul]
      have h₁ : (m:ℝ) ≤ q := Nat.cast_le.mpr hm.le
      exact add_le_add ((h.range_norm m).trans h₁)
        ((mul_le_of_le_one_right (by positivity) (h.mean_norm hq)).trans h₁)
    · have hmq : q ≤ m := le_of_not_gt hm
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmq
      have h₁ : (∑ i ∈ range k, ξ (q+i)) = ∑ i ∈ range k, ξ i :=
        sum_congr rfl (fun i _ => by rw [add_comm, h.modq])
      rw [sum_range_add, h₁, Nat.cast_add, add_mul, he, add_sub_add_left_eq_sub]
      exact ih k (by omega)

theorem Twist.period_ico (h : Twist q ξ) (hq : 0 < q) {a b : ℕ} (hab : a ≤ b) :
    ‖(∑ i ∈ Ico a b, ξ i) - ((b:ℂ) - a) * periodMean q ξ‖ ≤ 4 * (q:ℝ) := by
  rw [sum_Ico_eq_sub ξ hab, sub_mul, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans
    ((add_le_add (h.period_range hq b) (h.period_range hq a)).trans_eq (by ring))

theorem Twist.period_block (h : Twist q ξ) (hq : 0 < q) (hT : 0 ≤ T) :
    ‖(∑ i ∈ block 0 T, ξ i) - (T:ℂ) * periodMean q ξ‖ ≤ 5 * (q:ℝ) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₁ := h.period_ico hq (cut_mono hT)
  have he : ((cut T:ℂ) - cut 0) = ((⌊T⌋₊:ℝ):ℂ) := by simp [cut]
  rw [he] at h₁
  have h₂ : ‖(((⌊T⌋₊:ℝ):ℂ) - (T:ℂ)) * periodMean q ξ‖ ≤ 1 := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one T],
      by linarith [Nat.floor_le hT]⟩)).trans (h.mean_norm hq)
  have h₃ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_mul, sub_add_sub_cancel] at h₃
  exact h₃.trans (by linarith)


theorem sieve_discrepancy (hq : 0 < q) (hξ : Twist q ξ) (hT : 0 ≤ T)
    (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) :
    ‖(∑ n ∈ block 0 T, (divisorSum R c n:ℂ) * ξ n) -
      (T:ℂ) * sieveMean q R c ξ‖ ≤ 5 * (q:ℝ) * R := by
  rw [divisor_expand le_rfl hT, sieveMean, mul_sum, ← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 5 * (q:ℝ)))
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro d hd
  let f i := ξ (d*i)
  have h := (hξ.scale d).period_block hq (div_nonneg hT (Nat.cast_nonneg (α := ℝ) d))
  rw [Complex.ofReal_div,Complex.ofReal_natCast] at h
  rw [zero_div, show (c d:ℂ)*(∑ m ∈ block 0 (T/d), ξ (d*m)) -
      (T:ℂ)*((c d:ℂ)*(periodMean q (fun i => ξ (d*i))/d)) =
      ((∑ m ∈ block 0 (T/d), f m) - T / (d:ℂ) * periodMean q f) * (c d:ℂ) by
        unfold f; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem sieve_discrepancy_nat (hq : 0 < q) (hξ : Twist q ξ)
    (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ n ∈ Ico a b, ((divisorSum R c n:ℂ) * ξ n - sieveMean q R c ξ)‖ ≤
      10 * (q:ℝ) * R := by
  have h₀ (t : ℕ) :
      ‖∑ n ∈ Ico 1 (t+1), ((divisorSum R c n:ℂ) * ξ n - sieveMean q R c ξ)‖ ≤
        5 * (q:ℝ) * R := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel]
    simpa only [block,cut,Nat.floor_zero,zero_add,Nat.floor_natCast,Complex.ofReal_natCast]
      using sieve_discrepancy hq hξ (Nat.cast_nonneg t) hm
  have h₁ := h₀ (a-1)
  have h₂ := h₀ (b-1)
  rw [Nat.sub_add_cancel ha] at h₁
  rw [Nat.sub_add_cancel (ha.trans hab), ← sum_Ico_consecutive _ ha hab] at h₂
  have h := (norm_sub_le _ _).trans (add_le_add h₂ h₁)
  rw [add_sub_cancel_left] at h
  exact h.trans_eq (by ring)

theorem sieveMean_one (R : ℕ) (c : ℕ → ℝ) :
    sieveMean 1 R c (fun _ => 1) = (average R c:ℂ) := by
  simp [sieveMean, periodMean, average, Complex.ofReal_sum, div_eq_mul_inv]

theorem sieveSum_nonneg_bound (hξ : Twist q ξ)
    (hc : ∀ n, 0 ≤ divisorSum R c n) (s : Finset ℕ) :
    ‖∑ n ∈ s, (divisorSum R c n:ℂ) * ξ n‖ ≤ ∑ n ∈ s, divisorSum R c n := by
  apply norm_sum_le_of_le
  intro n _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc n)]
  exact mul_le_of_le_one_right (hc n) (hξ.bound n)


theorem sieveMean_le (hq : 0 < q) (hξ : Twist q ξ)
    (hc : ∀ n, 0 ≤ divisorSum R c n) (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) :
    ‖sieveMean q R c ξ‖ ≤ average R c := by
  by_contra! h
  let D := ‖sieveMean q R c ξ‖ - average R c
  have hd : 0 < D := sub_pos.mpr h
  let T := (5*(q:ℝ)*R + 5*(R:ℝ) + 1) / D
  have ht : 0 < T := by unfold T; positivity
  have he : T*D = 5*(q:ℝ)*R + 5*(R:ℝ) + 1 := div_mul_cancel₀ _ hd.ne'
  have h₁ := sieve_discrepancy hq hξ ht.le hm
  have h₂ := sieve_discrepancy (by decide : 0 < 1) (Twist.one 1) ht.le hm
  simp only [sieveMean_one,mul_one, Nat.cast_one,← Complex.ofReal_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₂
  rw [norm_sub_rev] at h₁
  have h₃ := (norm_le_norm_sub_add _ _).trans
    (add_le_add h₁ (sieveSum_nonneg_bound hξ hc (block 0 T)))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.le] at h₃
  unfold D at he
  linarith only [he,h₃,(abs_le.mp h₂).2]

theorem average_nonneg (hc : ∀ n, 0 ≤ divisorSum R c n)
    (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R) : 0 ≤ average R c :=
  (norm_nonneg _).trans (sieveMean_le (by decide : 0 < 1) (Twist.one 1) hc hm)

end Erdos470.Elementary
end
