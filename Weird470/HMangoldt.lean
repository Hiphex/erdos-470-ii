module

public import Weird470.HMertens

/-!
# Mertens with prime powers

A factorial identity bounds the discrepancy by the first Chebyshev sum
over prime powers divided by the endpoint. The difference between the two
versions of Mertens then handles higher powers without a separate estimate.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace Erdos470.Elementary

theorem lambda_nonnegative (n : ℕ) : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg

theorem prefix_dvd {n m : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) :
    m.divisors = (Icc 1 n).filter (fun d => d ∣ m) := by
  ext d
  rw [Nat.mem_divisors,mem_filter,mem_Icc]
  constructor
  · intro h
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm,(Nat.le_of_dvd hm h.1).trans hn⟩,h.1⟩
  · exact fun h => ⟨h.2,by omega⟩

theorem lambda_factorial (n : ℕ) :
    log (n.factorial:ℝ) = ∑ d ∈ Icc 1 n, Λ d * ((n/d:ℕ):ℝ) := by
  have h₁ : (∑ i ∈ Icc 1 n, log (i:ℝ)) = log (n.factorial:ℝ) := by
    rw [show Icc 1 n = Ico 1 (n+1) by ext i; simp, ← prod_Ico_id_eq_factorial n,
      Nat.cast_prod, log_prod]
    intro i hi
    exact Nat.cast_ne_zero.mpr (show 0 < i from (mem_Ico.mp hi).1).ne'
  rw [← h₁]
  have h₂ (m : ℕ) (hm : m ∈ Icc 1 n) :
      log (m:ℝ) = ∑ d ∈ Icc 1 n, if d ∣ m then Λ d else 0 := by
    rw [← ArithmeticFunction.vonMangoldt_sum, prefix_dvd (mem_Icc.mp hm).1 (mem_Icc.mp hm).2,
      sum_filter]
  rw [sum_congr rfl h₂,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const,nsmul_eq_mul,show Icc 1 n = Ioc 0 n by
    ext i; rw [mem_Icc,mem_Ioc]; omega,Nat.Ioc_filter_dvd_card_eq_div,mul_comm]

theorem lambda_mertens (n : ℕ) (hn : 1 ≤ n) :
    |(∑ i ∈ Icc 1 n, Λ i / i) - log (n:ℝ)| ≤ 7 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : log (n.factorial:ℝ) ≤ (∑ d ∈ Icc 1 n, Λ d/d) * n := by
    rw [lambda_factorial,sum_mul]
    apply sum_le_sum
    intro d hd
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (lambda_nonnegative _)
  have h₂ : (∑ d ∈ Icc 1 n, Λ d/d) * n ≤ log (n.factorial:ℝ) + Chebyshev.psi n := by
    rw [lambda_factorial,Chebyshev.psi,Nat.floor_natCast,show Ioc 0 n = Icc 1 n by
      ext i; rw [mem_Icc,mem_Ioc]; omega,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hd₁ := (mem_Icc.mp hd).1
    have hd₂ : 0 < (d:ℝ) := by exact_mod_cast hd₁
    have hu : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ hd₂,mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ n hd₁).le
    rw [div_mul_eq_mul_div,mul_div_assoc,← mul_add_one]
    exact mul_le_mul_of_nonneg_left hu (lambda_nonnegative _)
  have h₃ : Chebyshev.psi n ≤ 7 * (n:ℝ) := by
    refine (Chebyshev.psi_le_const_mul_self hp.le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) hp.le
  obtain ⟨hl,hu⟩ := log_factorial_bounds hn
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [h₁,hl,hp]
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [h₂,h₃,hu]


def logIndex (X n : ℕ) := log (n:ℝ)/log (X:ℝ)
def vm (X n : ℕ) : ℝ := Λ n / log (X:ℝ) / n
def wave (X : ℕ) (u : ℝ) (n : ℕ) : ℂ := ((Λ n / log (X:ℝ) : ℝ):ℂ) * signal u n
def waveSum (X : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) :=
  ∑ n ∈ band X a b, ξ n * wave X u n

variable {X q n : ℕ} {a b u ε : ℝ} {ξ : ℕ → ℂ}

theorem log_nat_nonnegative (n : ℕ) : 0 ≤ log (n:ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

theorem logIndex_nonneg (X n : ℕ) : 0 ≤ logIndex X n :=
  div_nonneg (log_nat_nonnegative _) (log_nat_nonnegative _)

theorem logIndex_mul {d n : ℕ} (X : ℕ) (hd : 0 < d) (hn : 0 < n) :
    logIndex X (d*n) = logIndex X d + logIndex X n := by
  unfold logIndex
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity),add_div]

theorem vm_nonneg (X n : ℕ) : 0 ≤ vm X n :=
  div_nonneg (div_nonneg (lambda_nonnegative _) (log_nat_nonnegative _)) (by positivity)

@[simp] theorem vm_one (X : ℕ) : vm X 1 = 0 := by simp [vm]
@[simp] theorem wave_one (X : ℕ) (u : ℝ) : wave X u 1 = 0 := by simp [wave]

@[simp] theorem norm_wave (X : ℕ) (u : ℝ) (n : ℕ) : ‖wave X u n‖ = vm X n := by
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg (lambda_nonnegative _) (log_nat_nonnegative _)),norm_signal,← div_eq_mul_inv]
  rfl

theorem Twist.wave_le (hξ : Twist q ξ) (X : ℕ) (u : ℝ) (n : ℕ) :
    ‖ξ n * wave X u n‖ ≤ vm X n := by
  rw [norm_mul,norm_wave]
  exact mul_le_of_le_one_left (vm_nonneg _ _) (hξ.bound _)

theorem Twist.waveSum_le (hξ : Twist q ξ) (X : ℕ) (a b u : ℝ) :
    ‖waveSum X a b ξ u‖ ≤ ∑ n ∈ band X a b, vm X n :=
  norm_sum_le_of_le _ (fun n _ => hξ.wave_le X u n)

theorem vm_band_pos (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |(∑ n ∈ band X a b, vm X n) - (b-a)| ≤ ε :=
  mertens_transfer (f := Λ) lambda_mertens he

theorem band_nonpos_sum {M : Type} [AddCommMonoid M] {F : ℕ → M}
    (hx : 1 < (X:ℝ)) (hF : F 1 = 0) (hb : b ≤ 0) :
    (∑ n ∈ band X a b, F n) = 0 := by
  apply sum_eq_zero
  intro n hn
  have hp : 0 < n := (mem_log_band hx hn).1
  have h₁ := (mem_Ioc.mp hn).2
  have h₂ : (X:ℝ)^b ≤ 1 :=
    (rpow_le_rpow_of_exponent_le hx.le hb).trans_eq (rpow_zero _)
  have h₃ : n ≤ 1 := by
    have hn' := (Nat.cast_le.mpr h₁).trans ((Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^b)).trans h₂)
    exact_mod_cast hn'
  rwa [show n=1 by omega]

theorem band_start_zero {M : Type} [AddCommMonoid M] {F : ℕ → M}
    (hx : 1 < (X:ℝ)) (hF : F 1 = 0) (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∑ n ∈ band X a b, F n) = ∑ n ∈ band X 0 b, F n := by
  rw [← band_split F hx.le ha hb,band_nonpos_sum hx hF le_rfl,zero_add]


structure BandControl (X : ℕ) (ε : ℝ) : Prop where
  base : 1 < (X:ℝ)
  mass : ∀ a b : ℝ, a ≤ b → (∑ n ∈ band X a b, vm X n) ≤ b-a+ε
  powers : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    (∑ n ∈ band X a b with ¬ n.Prime, vm X n) ≤ ε

theorem band_control (he : 0 < ε) : ∀ᶠ X : ℕ in atTop, BandControl X ε := by
  filter_upwards [vm_band_pos (half_pos he),mertens_band (half_pos he),eventually_ge_atTop 2]
    with X h h' hx
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  refine ⟨hx',?_,?_⟩
  · intro a b hab
    rcases le_total b 0 with hb | hb
    · rw [band_nonpos_sum hx' (vm_one _) hb]
      linarith
    rcases le_total 0 a with ha | ha
    · linarith [(abs_le.mp (h a b ha hab)).2]
    rw [band_start_zero hx' (vm_one _) ha hb]
    linarith [(abs_le.mp (h 0 b le_rfl hb)).2]
  · intro a b ha hab
    have h₁ := (abs_le.mp (h a b ha hab)).2
    have h₂ := (abs_le.mp (h' a b ha hab)).1
    have heq : (∑ n ∈ band X a b with n.Prime, vm X n) =
        ∑ n ∈ band X a b with n.Prime, log (n:ℝ) / log (X:ℝ) / n := by
      refine sum_congr rfl (fun n hn => ?_)
      rw [vm, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
    rw [← sum_filter_add_sum_filter_not (band X a b) Nat.Prime, heq] at h₁
    linarith only [h₁,h₂]

theorem BandControl.wave (h : BandControl X ε) (hξ : Twist q ξ) (hab : a ≤ b) (u : ℝ) :
    ‖waveSum X a b ξ u‖ ≤ b-a+ε :=
  (hξ.waveSum_le _ _ _ _).trans (h.mass a b hab)

theorem wave_prime (h : BandControl X ε) (hξ : Twist q ξ) (ha : 0 ≤ a) (hab : a ≤ b)
    (u : ℝ) :
    ‖waveSum X a b ξ u -
      ∑ p ∈ band X a b with p.Prime,
        ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p‖ ≤ ε := by
  have he : (∑ n ∈ band X a b with n.Prime, ξ n * wave X u n) =
      ∑ p ∈ band X a b with p.Prime,
        ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p := by
    refine sum_congr rfl (fun n hn => ?_)
    rw [wave, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
    ring
  rw [waveSum,← sum_filter_add_sum_filter_not (band X a b) Nat.Prime,← he, add_sub_cancel_left]
  exact (norm_sum_le_of_le _ (fun n _ => hξ.wave_le X u n)).trans (h.powers a b ha hab)

end Erdos470.Elementary
end
