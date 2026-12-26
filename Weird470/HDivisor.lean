module

public import Weird470.HAbel
public import Weird470.ProdSlow
public import Weird470.BrunWeights

/-!
# Expansion of divisor sums and bounded upper coefficients
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

/-- The upper coefficients in Brun's construction can be chosen bounded by one. -/
theorem bounded_weights (A : ℝ) (hA : 1 ≤ A) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ {z L R : ℕ}, 2 ≤ z → L₀ ≤ L → z^(20*L) ≤ R →
      ∃ c v, Weights z L R A c v ∧ ∀ d, |c d| ≤ 1 := by
  let L₀ := ⌈40+16*exp A⌉₊
  have hL : 40+16*exp A ≤ L₀ := Nat.le_ceil _
  have hpos : 1 ≤ L₀ := by
    have hr : (1:ℝ) ≤ L₀ := by linarith [exp_pos A]
    exact_mod_cast hr
  refine ⟨L₀,hpos,?_⟩
  intro z L R hz hl hr
  have hL' := hL.trans (Nat.cast_le.mpr hl)
  obtain ⟨u,v,h⟩ := Brun.pack (by omega : 1 ≤ z) hA hL'
  refine ⟨_,_,h.weights hz (hpos.trans hl) hA hr,?_⟩
  intro d
  by_cases hd : d ∈ Brun.codes z.primesLE
  · obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    have hs := mem_powerset.mp hS
    rw [Brun.encode_rad (Brun.primeSet_primesLE z) hs]
    exact h.sizeU _ hs
  · rw [Brun.encode, ite_eq_right hd, abs_zero]
    exact zero_le_one

variable {N T : ℝ} {d R : ℕ}

theorem block_dvd (hN : 0 ≤ N) (hT : 0 ≤ T) (hd : 0 < d) (F : ℕ → ℂ) :
    (∑ n ∈ block N T with d ∣ n, F n) = ∑ m ∈ block (N/d) (T/d), F (d*m) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  symm
  refine sum_bij (fun m _ => d*m) ?_ ?_ ?_ (by intros; rfl)
  · intro m hm
    obtain ⟨hm₁,hm₂⟩ := (mem_block (div_nonneg hN hd'.le) (div_nonneg hT hd'.le)).mp hm
    refine mem_filter.mpr ⟨(mem_block hN hT).mpr ?_, dvd_mul_right _ _⟩
    rw [Nat.cast_mul, mul_comm]
    exact ⟨(div_lt_iff₀ hd').mp hm₁, (le_div_iff₀ hd').mp hm₂⟩
  · exact fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hd e
  · intro n hn
    obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp hn
    refine ⟨m, (mem_block (div_nonneg hN hd'.le) (div_nonneg hT hd'.le)).mpr ?_,rfl⟩
    rw [div_lt_iff₀ hd', le_div_iff₀ hd',mul_comm]
    simpa only [Nat.cast_mul] using (mem_block hN hT).mp hn

theorem divisor_expand (hN : 0 ≤ N) (hT : 0 ≤ T) (R : ℕ) (c : ℕ → ℝ) (F : ℕ → ℂ) :
    (∑ n ∈ block N T, (divisorSum R c n:ℂ) * F n) =
      ∑ d ∈ Icc 1 R, (c d:ℂ) * ∑ m ∈ block (N/d) (T/d), F (d*m) := by
  simp only [divisorSum, sum_filter, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← block_dvd hN hT (mem_Icc.mp hd).1 F, sum_filter, mul_sum]
  refine sum_congr rfl (fun n _ => ?_)
  split <;> simp


/-- Harmonic test function in turns. -/
def signal (u : ℝ) (n : ℕ) : ℂ := phase (u * log (n:ℝ)) / n

theorem signal_mul (u : ℝ) (m n : ℕ) : signal u (m*n) = signal u m * signal u n := by
  by_cases hm : m = 0
  · simp [hm, signal]
  by_cases hn : n = 0
  · simp [hn, signal]
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [signal,signal,signal,Nat.cast_mul,Nat.cast_mul,log_mul hm' hn',mul_add,phase_add,
    div_mul_div_comm]

@[simp] theorem norm_signal (u : ℝ) (n : ℕ) : ‖signal u n‖ = (n:ℝ)⁻¹ := by
  rw [signal,norm_div,norm_phase,Complex.norm_natCast,one_div]

def sieveSum (N T : ℝ) (R : ℕ) (c : ℕ → ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ block N T, (divisorSum R c n:ℂ) * (ξ n * signal u n)

theorem sieve_expand (hN : 0 ≤ N) (hT : 0 ≤ T) (R : ℕ)
    (c : ℕ → ℝ) (ξ : ℕ → ℂ) (u : ℝ) :
    sieveSum N T R c ξ u =
      ∑ d ∈ Icc 1 R, (c d:ℂ) * signal u d *
        ∑ m ∈ block (N/d) (T/d), ξ (d*m) * phase (u * log (m:ℝ)) / m := by
  rw [sieveSum, divisor_expand hN hT]
  refine sum_congr rfl (fun d _ => ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl (fun m _ => ?_)
  rw [signal_mul]
  unfold signal
  ring

theorem reciprocal_upto {T : ℝ} (hT : 1 ≤ T) (hR : (R:ℝ) ≤ T) :
    (∑ d ∈ Icc 1 R, (d:ℝ)⁻¹) ≤ 1 + log T := by
  have h := separated_reciprocals (Icc 1 R) (f := fun d => (d:ℝ))
    (d := 1) zero_lt_one zero_lt_one hT
    (fun i hi => ⟨by exact_mod_cast (mem_Icc.mp hi).1,
      (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hR⟩)
    (fun i _ j _ hij => by exact_mod_cast hij)
  simpa using h


theorem sieve_high {a : ℝ} (ha : 0 < a) (b C : ℝ) {q : ℕ} (hq : 0 < q) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℕ in atTop,
      ∀ N T : ℝ, (X:ℝ)^a ≤ N → N ≤ T → T ≤ (X:ℝ)^b →
      ∀ R : ℕ, (R:ℝ) ≤ (X:ℝ)^(a/3) → ∀ c : ℕ → ℝ, (∀ d, |c d| ≤ 1) →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, (X:ℝ)^(a/3) ≤ |u| → |u| ≤ (X:ℝ)^C →
        ‖sieveSum N T R c ξ u‖ ≤ (X:ℝ)^(-κ) := by
  have h₃ : 0 < a/3 := by positivity
  obtain ⟨κ,hκ,h⟩ := log_harmonic_saved h₃ h₃ C
  have hs : ProdSlow (fun X =>
      (1 + b * log (X:ℝ)) * ((1 + b * log (X:ℝ) / log 2) * (q:ℝ))) := by
    have hs := (ProdSlow.const b).mul ProdSlow.logarithm
    exact ((ProdSlow.const 1).add hs).mul (((ProdSlow.const 1).add (by
      simpa only [div_eq_mul_inv] using hs.mul (ProdSlow.const (log 2)⁻¹))).mul (ProdSlow.const _))
  refine ⟨κ/2,half_pos hκ,?_⟩
  filter_upwards [h,hs.bound (half_pos hκ),eventually_ge_atTop 1] with X h hs hx
  intro N T hN hT hTX R hR c hc ξ hξ u hu hu'
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have hn := (one_le_rpow hx' ha.le).trans hN
  have ht := hn.trans hT
  have ht' := ht.trans hTX
  have hU := (rpow_le_rpow_of_exponent_le hx' (show a/3 ≤ a by linarith)).trans hN
  have hRT := (hR.trans hU).trans hT
  have hlog : 0 ≤ b * log (X:ℝ) := by rw [← log_rpow hp]; exact log_nonneg ht'
  let B := (1 + b * log (X:ℝ) / log 2) * (q / (X:ℝ)^κ)
  have hB : 0 ≤ B := by unfold B; positivity
  rw [sieve_expand (by linarith : 0 ≤ N) (by linarith : 0 ≤ T)]
  have hb : ∀ d ∈ Icc 1 R,
      ‖(c d:ℂ) * signal u d *
          ∑ m ∈ block (N/d) (T/d), ξ (d*m) * phase (u*log (m:ℝ)) / m‖ ≤ (d:ℝ)⁻¹ * B := by
    intro d hd
    have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    have hd' : (0:ℝ) < d := by linarith
    have hdR := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans hR
    have hnd : (X:ℝ)^(a/3) ≤ N/d := by
      rw [le_div_iff₀ hd']
      exact (mul_le_mul_of_nonneg_left hdR (by positivity)).trans
        ((rpow_add hp _ _).symm.le.trans ((rpow_le_rpow_of_exponent_le hx'
          (by linarith : a/3+a/3 ≤ a)).trans hN))
    have htd : log (T/d) ≤ b*log (X:ℝ) := by
      rw [← log_rpow hp]
      exact log_le_log (div_pos (by linarith) hd')
        ((div_le_self (by linarith) hd₁).trans hTX)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_signal]
    refine mul_le_mul (mul_le_of_le_one_left (by positivity) (hc d)) ?_
      (norm_nonneg _) (by positivity)
    exact (h _ _ u hnd (div_le_div_of_nonneg_right hT hd'.le) hu hu' q hq _
      (hξ.scale d)).trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (div_le_div_of_nonneg_right htd (by positivity))) (by positivity))
  refine (norm_sum_le_of_le _ hb).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (reciprocal_upto ht' (hRT.trans hTX)) hB).trans ?_
  rw [log_rpow hp]
  have hfinal := div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (X:ℝ)^κ)
  rw [← rpow_sub hp, show κ/2-κ = -(κ/2) by ring] at hfinal
  exact le_trans (le_of_eq (by unfold B; ring)) hfinal

end Erdos470.Elementary
end
