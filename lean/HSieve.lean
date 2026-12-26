import HSignal

/-!
# Uniform estimates for the Brun upper polynomial

The large frequencies use the additive twist estimate. For the smaller ones
we use bounded discrepancy and the discrete primitive of the phase.
-/
open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {q R X : ℕ} {ξ : ℕ → ℂ} {c : ℕ → ℝ} {N T u a b B : ℝ}

theorem sieve_low (hq : 0 < q) (hξ : Twist q ξ)
    (hc : ∀ n, 0 ≤ divisorSum R c n) (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R)
    (hn : 0 < N) (ht : N ≤ T) (u : ℝ) :
    ‖sieveSum N T R c ξ u‖ ≤ average R c * ‖∑ n ∈ block N T, signal u n‖ +
      10*(q:ℝ)*R * (1+8*|u|)/N := by
  have h := sieve_abel hq hξ hm hn ht u
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add h ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (sieveMean_le hq hξ hc hm) (norm_nonneg _)

theorem sieve_mass (hc : ∀ n, 0 ≤ divisorSum R c n) (hm : (∑ d ∈ Icc 1 R, |c d|) ≤ R)
    (hn : 0 < N) (ht : N ≤ T) :
    (∑ n ∈ block N T, divisorSum R c n / n) ≤
      average R c * (log T - log N + 2/N) + 10*(R:ℝ)/N := by
  have h := sieve_low (by decide : 0 < 1) (Twist.one 1) hc hm hn ht 0
  have he : sieveSum N T R c (fun _ => 1) 0 =
      ((∑ n ∈ block N T, divisorSum R c n / n:ℝ):ℂ) := by
    simp only [sieveSum,signal,zero_mul, phase_zero,one_mul,
      Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_natCast]
    simp only [div_eq_mul_inv, one_mul]
  rw [he, Complex.norm_real, Real.norm_eq_abs,Nat.cast_one,mul_one,abs_zero,mul_zero,
    add_zero,mul_one] at h
  exact (le_abs_self _).trans (h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (signal_trivial hn ht 0) (average_nonneg hc hm)) le_rfl))

private theorem signal_low_bound (hW : 1 ≤ log (X:ℝ)) (hp : 0 < (X:ℝ)) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hn : 1 ≤ N) (ht : N ≤ T) (ht' : T ≤ (X:ℝ)^b)
    (hu : (1+8*|u|)^2 ≤ N) :
    B / log (X:ℝ) * ‖∑ n ∈ block N T, signal u n‖ ≤
      B*(b+7) / (1+log (X:ℝ)*|u|) := by
  have hw : 0 < log (X:ℝ) := by linarith
  have hs := signal_trivial (by linarith : 0 < N) ht u
  have h₁ : log T ≤ b*log (X:ℝ) := (log_le_log (by linarith) ht').trans_eq (log_rpow hp _)
  have h₂ := log_nonneg hn
  have h₃ : 2/N ≤ 2 := (div_le_iff₀ (by linarith : 0 < N)).mpr (by linarith)
  have h₄ := signal_modulated hn ht hu
  have h₅ : ‖∑ n ∈ block N T, signal u n‖ * (1 + log (X:ℝ)*|u|) ≤
      (b+7)*log (X:ℝ) := by
    linarith only [h₁,h₂,h₃,hW,hs,mul_le_mul_of_nonneg_left h₄ hw.le]
  rw [le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ B/log (X:ℝ))).trans_eq
    (by field_simp)


theorem sieve_mass_eventually (ha : 0 < a) (hB : 0 ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ N T : ℝ, (X:ℝ)^a ≤ N → N ≤ T →
      ∀ R : ℕ, (R:ℝ) ≤ (X:ℝ)^(a/3) → ∀ c : ℕ → ℝ, (∀ n, 0 ≤ divisorSum R c n) →
      (∑ d ∈ Icc 1 R, |c d|) ≤ R → average R c ≤ B / log (X:ℝ) →
        (∑ n ∈ block N T, divisorSum R c n / n) ≤
          B * ((log T - log N) / log (X:ℝ)) + (X:ℝ)^(-(a/3)) := by
  have ha' : 0 < a/3 := by positivity
  filter_upwards [pow_eventually (2*B+10) ha',prod_nat_log_atTop.eventually
    (eventually_ge_atTop 1),eventually_ge_atTop 1] with X h₀ hW hX
  intro N T hN hT R hR c hc hm hu
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hp : 0 < (X:ℝ) := by linarith
  have hw : 0 < log (X:ℝ) := by linarith
  have hn := (one_le_rpow hx ha.le).trans hN
  have hn' : 0 < N := by linarith
  have ht := log_le_log hn' hT
  have h₁ := one_le_rpow hx ha'.le
  have h₂ : 2 * average R c + 10*R ≤ ((X:ℝ)^(a/3))^2 := by
    have hs := hu.trans (div_le_self hB hW)
    rw [sq]
    nlinarith only [hs,hR,mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (X:ℝ)^(a/3)),
      le_mul_of_one_le_right hB h₁]
  have h₃ : (2 * average R c + 10*R)/N ≤ (X:ℝ)^(-(a/3)) := by
    refine ((div_le_div_of_nonneg_right h₂ hn'.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hN)).trans_eq ?_
    rw [← rpow_mul_natCast hp.le,← rpow_sub hp]
    congr 1
    push_cast
    ring
  refine (sieve_mass hc hm hn' hT).trans ?_
  exact le_trans (le_of_eq (by ring)) (add_le_add
    (show average R c * (log T - log N) ≤ B * ((log T - log N) / log (X:ℝ)) from
      (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht)).trans_eq (by ring)) h₃)


/-- A uniform kernel estimate for low and high frequencies. -/
theorem sieve_kernel (ha : 0 < a) (hb : 0 ≤ b) (hB : 0 ≤ B) (C : ℝ) (hq : 0 < q) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop,
      ∀ N T : ℝ, (X:ℝ)^a ≤ N → N ≤ T → T ≤ (X:ℝ)^b →
      ∀ R : ℕ, (R:ℝ) ≤ (X:ℝ)^(a/3) → ∀ c : ℕ → ℝ, (∀ d, |c d| ≤ 1) →
      (∀ n, 0 ≤ divisorSum R c n) → (∑ d ∈ Icc 1 R, |c d|) ≤ R →
      average R c ≤ B / log (X:ℝ) →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, |u| ≤ (X:ℝ)^C →
        ‖sieveSum N T R c ξ u‖ ≤ B*(b+7) / (1+log (X:ℝ)*|u|) + (X:ℝ)^(-κ) := by
  obtain ⟨κ,hκ,hhi⟩ := sieve_high ha b C hq
  refine ⟨min κ (a/6), lt_min hκ (by positivity),?_⟩
  filter_upwards [hhi,pow_eventually 81 (by positivity : 0 < a/3),
    pow_eventually (90*(q:ℝ)) (by positivity : 0 < a/6),
    prod_nat_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with X hhi h₁ h₂ hW hX
  intro N T hN hT hT' R hR c hc hc' hm hu ξ hξ u huv
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hp : 0 < (X:ℝ) := by linarith
  have hw : 0 < log (X:ℝ) := by linarith
  have hn := (one_le_rpow hx ha.le).trans hN
  have hn' : 0 < N := by linarith
  rcases le_total ((X:ℝ)^(a/3)) |u| with hlarge | hsmall
  · exact (hhi _ _ hN hT hT' R hR c hc ξ hξ u hlarge huv).trans
      ((rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_left _ _))).trans
        (le_add_of_nonneg_left (by positivity)))
  have hu' : 1+8*|u| ≤ 9*(X:ℝ)^(a/3) := by linarith
  have h₃ : (1+8*|u|)^2 ≤ N := by
    calc
      _ ≤ (9*(X:ℝ)^(a/3))^2 := pow_le_pow_left₀ (by positivity) hu' _
      _ = 81 * ((X:ℝ)^(a/3))^2 := by ring
      _ ≤ (X:ℝ)^(a/3) * ((X:ℝ)^(a/3))^2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
      _ = (X:ℝ)^a := by
        rw [← rpow_mul_natCast hp.le, ← rpow_add hp]
        congr 1
        push_cast
        ring
      _ ≤ N := hN
  refine (sieve_low hq hξ hc' hm hn' hT u).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
      (signal_low_bound hW hp hb hB hn hT hT' h₃)
  · rw [div_le_iff₀ hn']
    calc
      _ ≤ 10*(q:ℝ)*(X:ℝ)^(a/3) * (9*(X:ℝ)^(a/3)) := by gcongr
      _ = 90*(q:ℝ)*((X:ℝ)^(a/3))^2 := by ring
      _ ≤ (X:ℝ)^(a/6)*((X:ℝ)^(a/3))^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
      _ = (X:ℝ)^(-(a/6)) * (X:ℝ)^a := by
        rw [← rpow_mul_natCast hp.le,← rpow_add hp,← rpow_add hp]
        congr 1
        push_cast
        ring
      _ ≤ _ := mul_le_mul
        (rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_right _ _))) hN
        (by positivity) (by positivity)

#print axioms sieve_kernel


theorem neg_power_eventually {κ ε : ℝ} (hκ : 0 < κ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^(-κ) ≤ ε :=
  ((tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually_le_const he

/-- Uniform form of (9) on arbitrary truncated intervals. -/
theorem sieve_cancel (ha : 0 < a) (hb : 0 ≤ b) (hB : 0 ≤ B) (C : ℝ) (hq : 0 < q)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N T : ℝ, (X:ℝ)^a ≤ N → N ≤ T → T ≤ (X:ℝ)^b →
      ∀ R : ℕ, (R:ℝ) ≤ (X:ℝ)^(a/3) → ∀ c : ℕ → ℝ, (∀ d, |c d| ≤ 1) →
      (∀ n, 0 ≤ divisorSum R c n) → (∑ d ∈ Icc 1 R, |c d|) ≤ R →
      average R c ≤ B / log (X:ℝ) →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
        ‖sieveSum N T R c ξ u‖ ≤ ε := by
  obtain ⟨κ,hκ,h⟩ := sieve_kernel ha hb hB C hq
  filter_upwards [h,neg_power_eventually hκ (half_pos he),
    prod_nat_log_atTop.eventually (eventually_ge_atTop (B*(b+7)/(ε/2)/t)),
    prod_nat_log_atTop.eventually (eventually_ge_atTop 0)] with X h h₁ h₂ hW
  intro N T hN hT hT' R hR c hc hc' hm hu ξ hξ u hut huv
  refine (h _ _ hN hT hT' R hR c hc hc' hm hu ξ hξ u huv).trans ?_
  have h₃ : B*(b+7)/(ε/2) ≤ log (X:ℝ) * |u| :=
    ((div_le_iff₀ ht).mp h₂).trans (mul_le_mul_of_nonneg_left hut hW)
  have h₄ : B*(b+7) / (1+log (X:ℝ)*|u|) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity), mul_comm (ε/2), ← div_le_iff₀ (half_pos he)]
    exact h₃.trans (le_add_of_nonneg_left zero_le_one)
  exact (add_le_add h₄ h₁).trans_eq (add_halves ε)

#print axioms sieve_cancel
end Erdos470.Elementary
end
