import HContract

/-!
# Selberg's arithmetic identity and exact finite convolution sums
-/

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section
namespace Erdos470.Elementary

def logWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => log (n:ℝ)*f n, by simp⟩

@[simp] theorem logWeight_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    logWeight f n = log (n:ℝ) * f n := rfl

theorem logWeight_mul (f g : ArithmeticFunction ℝ) :
    logWeight (f*g) = logWeight f * g + f * logWeight g := by
  apply ArithmeticFunction.ext
  intro n
  rw [logWeight_apply,ArithmeticFunction.add_apply,ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hm := mul_ne_zero_iff.mp (he ▸ hn : p.1*p.2 ≠ 0)
  rw [logWeight_apply, logWeight_apply,← he,Nat.cast_mul,
    log_mul (Nat.cast_ne_zero.mpr hm.1) (Nat.cast_ne_zero.mpr hm.2)]
  ring

theorem logWeight_zeta : logWeight (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [logWeight_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn,
      Nat.cast_one,mul_one,ArithmeticFunction.log_apply]

theorem selberg_identity :
    logWeight Λ + Λ * Λ = (μ : ArithmeticFunction ℝ) * logWeight ArithmeticFunction.log := by
  calc
    _ = (logWeight Λ * (ζ : ArithmeticFunction ℝ) + Λ * ArithmeticFunction.log) *
        (μ : ArithmeticFunction ℝ) := by
      rw [add_mul,mul_assoc,ArithmeticFunction.coe_zeta_mul_coe_moebius,mul_one,
        mul_assoc,ArithmeticFunction.log_mul_moebius_eq_vonMangoldt]
    _ = _ := by
      rw [← logWeight_zeta,← logWeight_mul, ArithmeticFunction.vonMangoldt_mul_zeta,
        logWeight_zeta,mul_comm]

theorem rho_mul (z m n : ℕ) : rho z (m*n) = rho z m * rho z n := by
  have he : Rough z (m*n) ↔ Rough z m ∧ Rough z n :=
    ⟨fun h => ⟨h.of_dvd (dvd_mul_right _ _),h.of_dvd (dvd_mul_left _ _)⟩,
      fun h => h.1.mul h.2⟩
  simp only [rho,he]
  split_ifs <;> simp_all

variable {X m d : ℕ} {a b : ℝ}

theorem mem_shift_band (hx : 1 < (X:ℝ)) (hd : 0 < d) (hm : 0 < m) :
    m ∈ band X (a-logIndex X d) (b-logIndex X d) ↔ d*m ∈ band X a b := by
  rw [mem_log_band_iff hx hm,mem_log_band_iff hx (Nat.mul_pos hd hm)]
  change a - logIndex X d < logIndex X m ∧ logIndex X m ≤ b - logIndex X d ↔
    a < logIndex X (d*m) ∧ logIndex X (d*m) ≤ b
  rw [logIndex_mul X hd hm]
  constructor <;> intro h <;> constructor <;> linarith

theorem positive_band {X n : ℕ} {a b : ℝ} (hn : n ∈ band X a b) : 0 < n :=
  (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1


theorem band_convolution_sum {M : Type} [AddCommMonoid M] (hx : 1 < (X:ℝ)) (a b : ℝ)
    (f : ℕ → ℕ → M) :
    (∑ n ∈ band X a b, ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, ∑ m ∈ band X (a-logIndex X d) (b-logIndex X d), f d m := by
  have h (n : ℕ) (hn : n ∈ band X a b) :
      (∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, if d ∣ n then f d (n/d) else 0 := by
    rw [Nat.sum_divisorsAntidiagonal f,prefix_dvd (positive_band hn) (mem_Ioc.mp hn).2,
      sum_filter]
  rw [sum_congr rfl h, sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd' : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ => d*m) ?_ ?_ ?_ ?_
  · intro m hm
    exact mem_filter.mpr ⟨(mem_shift_band hx hd' (positive_band hm)).mp hm,dvd_mul_right _ _⟩
  · exact fun m _ n _ h => Nat.eq_of_mul_eq_mul_left hd' h
  · intro n hn
    obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp hn
    have hm := Nat.pos_of_dvd_of_pos (dvd_mul_left m d) (positive_band hn)
    exact ⟨m,(mem_shift_band hx hd' hm).mpr hn,rfl⟩
  · intro m hm
    rw [Nat.mul_div_cancel_left _ hd']

/-- A harmonic convolution after twisting and removing primes up to z. -/
theorem harmonic_convolution (hx : 1 < (X:ℝ)) (a b : ℝ) (z : ℕ)
    (ξ : ℕ → ℂ) (u : ℝ) (f g : ArithmeticFunction ℝ) :
    (∑ n ∈ band X a b, (((f*g) n:ℝ):ℂ) * rho z n * ξ n * signal u n) =
      ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, (f d:ℂ) * rho z d * signal u d *
        ∑ m ∈ band X (a-logIndex X d) (b-logIndex X d),
          (g m:ℂ) * rho z m * ξ (d*m) * signal u m := by
  let F := fun d m : ℕ => (f d:ℂ) * rho z d * signal u d *
    ((g m:ℂ) * rho z m * ξ (d*m) * signal u m)
  have he := band_convolution_sum hx a b F
  simp only [mul_sum]
  refine Eq.trans ?_ he
  refine sum_congr rfl (fun n hn => ?_)
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul,sum_mul,sum_mul]
  refine sum_congr rfl (fun p hp => ?_)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, rho_mul, signal_mul,
    Complex.ofReal_mul,Complex.ofReal_mul]
  unfold F
  ring


def siftTwist (z : ℕ) (ξ : ℕ → ℂ) (n : ℕ) := (rho z n:ℂ) * ξ n

def weightedRough (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ band X a b, (logIndex X n:ℂ)^2 * (siftTwist z ξ n * signal u n)

def logRough (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ band X a b, (logIndex X n:ℂ) * (siftTwist z ξ n * signal u n)

def roughRHS (X z : ℕ) (a b : ℝ) (ξ : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, (μ d:ℂ) * rho z d * signal u d *
    weightedRough X z (a-logIndex X d) (b-logIndex X d) (fun m => ξ (d*m)) u

theorem sum_zero_one {M : Type} [AddCommMonoid M]
    {f : ℕ → M} (hx : 1 ≤ (X:ℝ)) (hb : 0 ≤ b) (hf : f 1 = 0) :
    (∑ n ∈ band X 0 b, f n) = ∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, f n := by
  simpa [hf] using band_prefix X 0 b f hx hb

theorem double_conv_identity (hx : 1 < (X:ℝ)) (a : ℝ) (hb : 0 ≤ b)
    (ξ : ℕ → ℂ) (u : ℝ) :
    doubleWave X a b ξ u =
      ∑ n ∈ band X a b, (((Λ * Λ) n:ℝ):ℂ) * ξ n * signal u n / (log (X:ℝ):ℂ)^2 := by
  let F := fun d m : ℕ => ξ (d*m) * wave X u m * wave X u d
  have h : doubleTerm X a b ξ u 1 = 0 := by simp [doubleTerm]
  rw [doubleWave, sum_zero_one hx.le hb h]
  simp only [doubleTerm,sectionWave,waveSum,sum_mul]
  rw [← band_convolution_sum hx a b F]
  refine sum_congr rfl (fun n hn => ?_)
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul,sum_mul,sum_div]
  refine sum_congr rfl (fun p hp => ?_)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1,signal_mul]
  unfold F wave
  push_cast
  ring

theorem rough_single_identity (hx : 1 < (X:ℝ)) (a b : ℝ) (z : ℕ)
    (ξ : ℕ → ℂ) (u : ℝ) :
    logRough X z a b ξ u =
      ∑ d ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, (rho z d:ℂ) * signal u d *
        waveSum X (a-logIndex X d) (b-logIndex X d)
          (siftTwist z (fun m => ξ (d*m))) u := by
  have he := harmonic_convolution hx a b z ξ u (ζ : ArithmeticFunction ℝ) Λ
  rw [ArithmeticFunction.zeta_mul_vonMangoldt] at he
  trans ((∑ n ∈ band X a b,
      (ArithmeticFunction.log n:ℂ) * rho z n * ξ n * signal u n) / (log (X:ℝ):ℂ))
  · rw [logRough, sum_div]
    exact sum_congr rfl (fun n hn => by
      unfold logIndex siftTwist
      rw [ArithmeticFunction.log_apply]
      push_cast
      ring)
  rw [he,sum_div]
  refine sum_congr rfl (fun d hd => ?_)
  have hd' : d ≠ 0 := (show 0 < d from (mem_Icc.mp hd).1).ne'
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hd', Nat.cast_one,
    Complex.ofReal_one,one_mul,waveSum,mul_sum,mul_sum,sum_div]
  exact sum_congr rfl (fun m _ => by unfold wave siftTwist; push_cast; ring)


theorem rough_selberg_identity (hx : 1 < (X:ℝ)) (a : ℝ) (hb : 0 ≤ b)
    (z : ℕ) (ξ : ℕ → ℂ) (u : ℝ) :
    firstWave X a b (siftTwist z ξ) u + doubleWave X a b (siftTwist z ξ) u =
      roughRHS X z a b ξ u := by
  have he := harmonic_convolution hx a b z ξ u (μ : ArithmeticFunction ℝ)
    (logWeight ArithmeticFunction.log)
  rw [← selberg_identity] at he
  trans ((∑ n ∈ band X a b,
      (((logWeight Λ + Λ * Λ) n:ℝ):ℂ) * rho z n * ξ n * signal u n) /
        (log (X:ℝ):ℂ)^2)
  · rw [firstWave,double_conv_identity hx a hb,← sum_add_distrib,sum_div]
    refine sum_congr rfl (fun n hn => ?_)
    rw [ArithmeticFunction.add_apply,logWeight_apply]
    unfold logIndex siftTwist wave
    push_cast
    ring
  rw [he,roughRHS,sum_div]
  refine sum_congr rfl (fun d hd => ?_)
  rw [ArithmeticFunction.intCoe_apply,weightedRough,mul_sum,mul_sum,sum_div]
  refine sum_congr rfl (fun m hm => ?_)
  rw [logWeight_apply,ArithmeticFunction.log_apply]
  unfold logIndex siftTwist
  push_cast
  ring

#print axioms rough_selberg_identity
#print axioms rough_single_identity
end Erdos470.Elementary
end
