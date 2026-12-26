module

public import Weird470.Variance
public import Weird470.Cyclic

@[expose] public section

open Finset PrimeReduction PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Smoothing

/-! # Fourier reduction of the finite progression sum -/

def wave (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, (f n:ℂ) * phase (t * n)

theorem phase_nat_mul (n : ℕ) (t : ℝ) :
    phase ((n:ℝ)*t) = phase t ^ n := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

@[simp] theorem phase_nat (n : ℕ) : phase (n:ℝ) = 1 := by
  rw [← mul_one (n:ℝ), phase_nat_mul]
  simp [phase, Complex.exp_two_pi_mul_I]

theorem wave_reflect (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) :
    wave s f (1-t) = conj (wave s f t) := by
  rw [wave, wave, map_sum]
  apply sum_congr rfl
  intro n _
  rw [sub_mul, one_mul, phase_sub, phase_nat, one_mul, map_mul, Complex.conj_ofReal]

theorem phase_range (q n : ℕ) (hq : 0 < q) :
    (∑ j ∈ range q, phase ((j:ℝ)/q*n)) = if q ∣ n then (q:ℂ) else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have ht : phase ((n:ℝ)/q) = 1 ↔ q ∣ n := by
    rw [← stdAddChar_nat, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, ZMod.natCast_eq_zero_iff]
  have hpow : phase ((n:ℝ)/q)^q = 1 := by
    rw [← phase_nat_mul, mul_div_cancel₀ _ hq', phase_nat]
  have he : ∀ j : ℕ, phase ((j:ℝ)/q*n) = phase ((n:ℝ)/q)^j := by
    intro j
    rw [← phase_nat_mul]
    congr 1
    ring
  simp_rw [he]
  split
  · rename_i hd
    simp [ht.mpr hd]
  · rename_i hd
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr (mt ht.mp hd))
    rw [geom_sum_mul, hpow, sub_self]

theorem progression_fourier (s : Finset ℕ) (f : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    (∑ j ∈ range q, wave s f ((j:ℝ)/q)) =
       (q:ℂ) * ((∑ n ∈ s with q ∣ n, f n : ℝ):ℂ) := by
  simp only [wave]
  rw [sum_comm, sum_filter, Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, phase_range q n hq]
  split <;> simp [mul_comm]

theorem progression_bound (s : Finset ℕ) (f : ℕ → ℝ) {q : ℕ} (hq : 0 < q) :
    (q:ℝ) * |∑ n ∈ s with q ∣ n, f n| ≤ ∑ j ∈ range q, ‖wave s f ((j:ℝ)/q)‖ := by
  have h := norm_sum_le (range q) (fun j => wave s f ((j:ℝ)/q))
  simpa only [progression_fourier s f hq, norm_mul, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs] using h

variable {s : Finset ℕ} {f : ℕ → ℝ} {E C T : ℝ}

/-- The estimate near zero and decay away from zero are kept separate.
Only nonnegative frequencies up to a half-turn are needed. -/
structure LinearInput (s : Finset ℕ) (f : ℕ → ℝ) (E C T : ℝ) : Prop where
  positive : 0 < T
  error : 0 ≤ E
  decay : 0 ≤ C
  low : ∀ t : ℝ, 0 ≤ t → t ≤ T → ‖wave s f t‖ ≤ E
  high : ∀ t : ℝ, T < t → t ≤ 1/2 → ‖wave s f t‖ * t^2 ≤ C

def major (E C T : ℝ) := 4 * (E*T^2 + C)

theorem LinearInput.majorant (h : LinearInput s f E C T) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ‖wave s f t‖ ≤ major E C T / (T+t)^2 := by
  have hT := h.positive
  have hE := h.error
  have hC := h.decay
  rw [le_div_iff₀ (by positivity : 0 < (T+t)^2)]
  unfold major
  rcases le_or_gt t T with hh|hh
  · calc
      _ ≤ E*(T+t)^2 := mul_le_mul_of_nonneg_right (h.low t ht hh) (sq_nonneg _)
      _ ≤ E*(T+T)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hE
      _ ≤ _ := by linarith
  · calc
      _ ≤ ‖wave s f t‖*(t+t)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
      _ ≤ _ := by nlinarith only [h.high t hh ht', mul_nonneg hE (sq_nonneg T)]

theorem LinearInput.symmetric (h : LinearInput s f E C T) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖wave s f t‖ ≤ major E C T / (T+t)^2 + major E C T / (T+(1-t))^2 := by
  have hE := h.error
  have hC := h.decay
  have hM : 0 ≤ major E C T := by unfold major; positivity
  rcases le_or_gt t (1/2) with hh|hh
  · exact (h.majorant ht hh).trans (le_add_of_nonneg_right (by positivity))
  · have hc := h.majorant (t := 1-t) (by linarith) (by linarith)
    rw [wave_reflect, Complex.norm_conj] at hc
    exact hc.trans (le_add_of_nonneg_left (by positivity))

theorem telescope_one {q : ℕ} (hq : 0 < q) (ht : 0 < T) (j : ℕ) :
    1/(T+((j:ℝ)+1)/q)^2 ≤ (q:ℝ) * (1/(T+j/q)-1/(T+((j:ℝ)+1)/q)) := by
  have hq' : (0:ℝ) < q := by positivity
  let a : ℝ := T+(j:ℝ)/q
  let b : ℝ := T+((j:ℝ)+1)/q
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hsub : b-a = 1/(q:ℝ) := by unfold a b; ring
  have hab : a ≤ b := by
    have h : 0 < 1/(q:ℝ) := by positivity
    linarith
  change 1/b^2 ≤ q * (1/a-1/b)
  calc
    _ ≤ 1/(a*b) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ = (q:ℝ) * (1/a - 1/b) := by
      rw [one_div, one_div, one_div, inv_sub_inv ha.ne' hb.ne', hsub]
      field_simp

theorem telescope_sum {q : ℕ} (hq : 0 < q) (ht : 0 < T) {D : ℝ} (hd : 0 ≤ D) (n : ℕ) :
    (∑ j ∈ range n, D/(T+((j:ℝ)+1)/q)^2) ≤ D*q/T := by
  let F := fun i : ℕ => -(1/(T+(i:ℝ)/q))
  calc
    _ ≤ ∑ j ∈ range n, D*q*(F (j+1)-F j) := by
      apply sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left (telescope_one hq ht j) hd
      unfold F
      push_cast
      rw [div_eq_mul_one_div D, neg_sub_neg, mul_assoc D]
      exact h
    _ = D*q*(F n - F 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ D*q/T := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [F,Nat.cast_zero,zero_div,add_zero]
      linarith [show 0 ≤ 1/(T+(n:ℝ)/q) by positivity]

theorem LinearInput.one_progression (h : LinearInput s f E C T)
    {q : ℕ} (hq : 0 < q) :
    |∑ n ∈ s with q ∣ n, f n| ≤ E/q + 2 * major E C T/T := by
  have hT := h.positive
  have hE := h.error
  have hC := h.decay
  have hD : 0 ≤ major E C T := by unfold major; positivity
  have hq' : (0:ℝ) < q := by positivity
  let F := fun j : ℕ => major E C T / (T+((j:ℝ)+1)/q)^2
  have hmain : (∑ j ∈ range (q-1), F j) ≤ major E C T*q/T :=
    telescope_sum hq hT hD (q-1)
  have hsum : (∑ j ∈ range (q-1), ‖wave s f (((j:ℝ)+1)/q)‖) ≤
      ∑ j ∈ range (q-1), (F j + F (q-1-1-j)) := by
    apply sum_le_sum
    intro j hj
    apply mem_range.mp at hj
    have hjq : (j:ℝ)+1 ≤ q := by exact_mod_cast (by omega : j+1 ≤ q)
    have ht : ((j:ℝ)+1)/q ≤ 1 := (div_le_one hq').mpr hjq
    have hu : ((q-1-1-j:ℕ):ℝ) + 1 = q-((j:ℝ)+1) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (by omega : q-1-1-j+1+(j+1) = q)
    unfold F
    rw [hu,sub_div,div_self hq'.ne']
    exact h.symmetric (by positivity) ht
  rw [sum_add_distrib,sum_range_reflect F] at hsum
  have hz := h.low 0 le_rfl hT.le
  have hall := progression_bound s f hq
  conv_rhs at hall =>
    arg 1
    rw [show q = q-1+1 by omega]
  rw [sum_range_succ'] at hall
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_div] at hall
  apply le_of_mul_le_mul_left _ hq'
  calc
    _ ≤ _ := hall
    _ ≤ (major E C T*q/T + major E C T*q/T) + E :=
      add_le_add (hsum.trans (add_le_add hmain hmain)) hz
    _ = _ := by field_simp; ring

theorem LinearInput.typeI_bound {X H U : ℕ}
    (h : LinearInput (outer X H) f E C T) :
    PrimeReduction.typeI X (3*H) U f ≤
      E*(1+Real.log (U:ℝ)) + U*(2 * major E C T/T) := by
  have harm : (∑ q ∈ Icc 1 U, (q:ℝ)⁻¹) ≤ 1 + Real.log (U:ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log U
  unfold PrimeReduction.typeI
  calc
    _ ≤ ∑ q ∈ Icc 1 U, (E/q + 2*major E C T/T) := by
      apply sum_le_sum
      intro q hq
      exact h.one_progression (mem_Icc.mp hq).1
    _ = E*(∑ q ∈ Icc 1 U, (q:ℝ)⁻¹) + U*(2 * major E C T/T) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      rw [mul_sum]
      simp only [div_eq_mul_inv]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left harm h.error) _


end Erdos470.Smoothing
end
