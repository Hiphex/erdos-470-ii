import WeightedTarget

/-!
# Shift densities and the fourth power of sieve coefficients

The mean square of the shift density is controlled by the fourth
power sum in Majorant. The proof works directly with divisor sums.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary

variable {R X H : ℕ} {c : ℕ → ℝ} {C : ℝ}

private lemma count_multiples (x T : ℕ) {m : ℕ} (hm : 0 < m) :
    |(∑ n ∈ Ioc x (x + T), if m ∣ n then (1 : ℝ) else 0) - (T : ℝ) / m| ≤ 1 := by
  have pref (b : ℕ) :
      (∑ n ∈ Ioc 0 b, if m ∣ n then (1 : ℝ) else 0) = ((b / m : ℕ) : ℝ) := by
    rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
  have split : (∑ n ∈ Ioc x (x + T), if m ∣ n then (1 : ℝ) else 0) =
      (((x + T) / m : ℕ) : ℝ) - ((x / m : ℕ) : ℝ) := by
    have hd : Disjoint (Ioc 0 x) (Ioc x (x + T)) := Ioc_disjoint_Ioc.mpr (by omega)
    rw [← pref, ← pref, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) (Nat.le_add_right x T),
      sum_union hd]
    ring
  have hs : ((↑(x+T : ℕ) : ℝ) / m) = (x : ℝ) / m + (T : ℝ) / m := by
    rw [Nat.cast_add, add_div]
  have lo (b : ℕ) : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / m := Nat.cast_div_le
  rw [split, abs_le]
  constructor <;> linarith only [hs, lo x, lo (x + T),
    PrimeReduction.Lattice.quotient_upper x hm,
    PrimeReduction.Lattice.quotient_upper (x+T) hm]

private lemma divisor_average {ι : Type} (s : Finset ι) (d : ι → ℕ) (w : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) (x T : ℕ) :
    (∑ n ∈ Ioc x (x+T), ∑ i ∈ s, if d i ∣ n then w i else 0) ≤
      T * (∑ i ∈ s, w i / d i) + ∑ i ∈ s, |w i| := by
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have he := mul_le_mul_of_nonneg_right (count_multiples x T (hd i hi)) (abs_nonneg (w i))
  rw [← abs_mul, sub_mul, sum_mul, one_mul] at he
  simp only [ite_mul, one_mul,zero_mul] at he
  rw [show T*(w i/d i) = ((T:ℝ)/d i)*w i by ring]
  linarith only [(abs_le.mp he).2]

theorem Majorant.interval (h : Majorant R c C) (x T : ℕ) :
    ∑ n ∈ Ioc x (x+T), divisorSum R c n ≤ T*C + R := by
  simp only [divisorSum, sum_filter]
  exact (divisor_average (Icc 1 R) id c (fun _ hi => (mem_Icc.mp hi).1) x T).trans
    (add_le_add (mul_le_mul_of_nonneg_left h.mean (Nat.cast_nonneg _)) h.mass)

theorem Majorant.upper (h : Majorant R c C) (n : ℕ) : divisorSum R c n ≤ R :=
  (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans h.mass))

def divisorPairs (R : ℕ) := Icc 1 R ×ˢ Icc 1 R

abbrev shiftGcd (p : ℕ × ℕ) := p.1.gcd p.2
abbrev shiftPeriod (p : ℕ × ℕ) := p.1.lcm p.2

def pairCoeff (c : ℕ → ℝ) (p : ℕ × ℕ) := c p.1*c p.2

def shiftCoeff (c : ℕ → ℝ) (p : ℕ × ℕ) := pairCoeff c p / shiftPeriod p

def shiftDensity (R : ℕ) (c : ℕ → ℝ) (a : ℕ) :=
  ∑ p ∈ divisorPairs R, if shiftGcd p ∣ a then shiftCoeff c p else 0

variable {p z : ℕ × ℕ}

theorem pair_sides (hp : p ∈ divisorPairs R) :
    (1 ≤ p.1 ∧ p.1 ≤ R) ∧ (1 ≤ p.2 ∧ p.2 ≤ R) := by
  simpa only [divisorPairs, mem_product, mem_Icc] using hp

theorem shiftPeriod_bounds (hp : p ∈ divisorPairs R) :
    1 ≤ shiftPeriod p ∧ shiftPeriod p ≤ R^2 := by
  obtain ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩ := pair_sides hp
  rw [sq]
  exact ⟨Nat.lcm_pos hl hl', (Nat.lcm_le_mul hl hl').trans (Nat.mul_le_mul hu hu')⟩

theorem shiftGcd_mem (hp : p ∈ divisorPairs R) : shiftGcd p ∈ Icc 1 R := by
  obtain ⟨⟨hl,hu⟩,_⟩ := pair_sides hp
  exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hl,(Nat.gcd_le_left _ hl).trans hu⟩

theorem Majorant.pair_mass (h : Majorant R c C) :
    ∑ p ∈ divisorPairs R, |pairCoeff c p| ≤ (R:ℝ)^2 := by
  have he := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h.mass 2
  simpa only [pairCoeff, divisorPairs, sum_product, abs_mul, sq, sum_mul_sum] using he

theorem Majorant.shift_mass (h : Majorant R c C) :
    ∑ p ∈ divisorPairs R, |shiftCoeff c p| ≤ (R:ℝ)^2 := by
  apply le_trans _ h.pair_mass
  refine sum_le_sum fun p hp => ?_
  rw [shiftCoeff, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (shiftPeriod p))]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast (shiftPeriod_bounds hp).1)

theorem Majorant.shift_upper (h : Majorant R c C) (a : ℕ) :
    |shiftDensity R c a| ≤ (R:ℝ)^2 := by
  rw [shiftDensity, ← sum_filter]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans h.shift_mass)



private def pairMean (c : ℕ → ℝ) (p : ℕ × ℕ) :=
  (c p.1 / p.1) * (c p.2 / p.2)

private lemma shiftCoeff_eq (hp : p ∈ divisorPairs R) :
    shiftCoeff c p = pairMean c p * shiftGcd p := by
  have h₁ : 0 < (p.1:ℝ) := by exact_mod_cast (pair_sides hp).1.1
  have h₂ : 0 < (p.2:ℝ) := by exact_mod_cast (pair_sides hp).2.1
  have h₃ : 0 < (shiftPeriod p:ℝ) := by exact_mod_cast (shiftPeriod_bounds hp).1
  have he : (shiftGcd p:ℝ)*shiftPeriod p = (p.1:ℝ)*p.2 := by
    exact_mod_cast Nat.gcd_mul_lcm _ _
  unfold shiftCoeff pairMean pairCoeff
  rw [div_eq_iff h₃.ne', mul_assoc, he]
  field_simp

private lemma main_entry (hp : p ∈ divisorPairs R) (hz : z ∈ divisorPairs R) :
    shiftCoeff c p * shiftCoeff c z / (shiftGcd p).lcm (shiftGcd z) =
      pairMean c p * pairMean c z * ((shiftGcd p).gcd (shiftGcd z):ℝ) := by
  have hm : 0 < ((shiftGcd p).lcm (shiftGcd z):ℝ) := by
    exact_mod_cast Nat.lcm_pos (mem_Icc.mp (shiftGcd_mem hp)).1 (mem_Icc.mp (shiftGcd_mem hz)).1
  have he : ((shiftGcd p).gcd (shiftGcd z):ℝ)*(shiftGcd p).lcm (shiftGcd z) =
      (shiftGcd p:ℝ)*shiftGcd z := by exact_mod_cast Nat.gcd_mul_lcm _ _
  rw [shiftCoeff_eq hp, shiftCoeff_eq hz, div_eq_iff hm.ne', mul_assoc (_ * _), he]
  ring

private lemma gcd_total (hp : p ∈ divisorPairs R) (z : ℕ × ℕ) :
    ((shiftGcd p).gcd (shiftGcd z):ℝ) = ∑ r ∈ Icc 1 R,
      if r ∣ shiftGcd p ∧ r ∣ shiftGcd z then (r.totient:ℝ) else 0 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (shiftGcd_mem hp)
  let w := (shiftGcd p).gcd (shiftGcd z)
  have hw : 0 < w := Nat.gcd_pos_of_pos_left _ h₁
  have hu : w ≤ R := (Nat.gcd_le_left _ h₁).trans h₂
  have hf : (Icc 1 R).filter (· ∣ w) = w.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,hw.ne'⟩
    · rintro ⟨hd,hn⟩
      exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hn⟩),
        (Nat.le_of_dvd hw hd).trans hu⟩,hd⟩
  simp only [← Nat.dvd_gcd_iff]
  rw [← sum_filter, hf, ← Nat.cast_sum, Nat.sum_totient]

private lemma mean_multiples (R : ℕ) (c : ℕ → ℝ) (r : ℕ) :
    ∑ p ∈ divisorPairs R with r ∣ shiftGcd p, pairMean c p = (atDenom R c r)^2 := by
  simp only [atDenom, sq, sum_filter, divisorPairs, sum_product, sum_mul_sum, shiftGcd,
    Nat.dvd_gcd_iff, pairMean]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : r ∣ i <;> by_cases hj : r ∣ j <;> simp [hi,hj]

/-- Averaging the square of the shift density over a period gives the
totient-weighted fourth moment of the original divisor coefficients. -/
theorem shift_main (R : ℕ) (c : ℕ → ℝ) :
    ∑ p ∈ divisorPairs R, ∑ z ∈ divisorPairs R,
      shiftCoeff c p * shiftCoeff c z / (shiftGcd p).lcm (shiftGcd z) = energy R c := by
  calc
    _ = ∑ p ∈ divisorPairs R, ∑ r ∈ Icc 1 R, ∑ z ∈ divisorPairs R,
      if r ∣ shiftGcd p ∧ r ∣ shiftGcd z then
        pairMean c p * pairMean c z * (r.totient:ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z hz => ?_
      rw [main_entry hp hz, gcd_total hp z, mul_sum]
      simp only [mul_ite, mul_zero]
    _ = ∑ r ∈ Icc 1 R, (∑ p ∈ divisorPairs R with r ∣ shiftGcd p, pairMean c p)^2 *
        (r.totient:ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sq, sum_filter, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      by_cases hp : r ∣ shiftGcd p <;> by_cases hz : r ∣ shiftGcd z <;> simp [hp,hz]
    _ = _ := by
      unfold energy
      refine sum_congr rfl fun r _ => ?_
      rw [mean_multiples]
      ring



theorem Majorant.shift_interval (h : Majorant R c C) (x T : ℕ) :
    ∑ a ∈ Ioc x (x+T), (shiftDensity R c a)^2 ≤ T*C + (R:ℝ)^4 := by
  let S := divisorPairs R ×ˢ divisorPairs R
  let w (p : (ℕ × ℕ) × (ℕ × ℕ)) := shiftCoeff c p.1 * shiftCoeff c p.2
  let d (p : (ℕ × ℕ) × (ℕ × ℕ)) := (shiftGcd p.1).lcm (shiftGcd p.2)
  have hd (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ S) : 0 < d p :=
    Nat.lcm_pos (mem_Icc.mp (shiftGcd_mem (mem_product.mp hp).1)).1
      (mem_Icc.mp (shiftGcd_mem (mem_product.mp hp).2)).1
  have hsum (a : ℕ) : (shiftDensity R c a)^2 = ∑ p ∈ S, if d p ∣ a then w p else 0 := by
    simp only [S,d,w,shiftDensity,sq,sum_mul_sum,sum_product,Nat.lcm_dvd_iff]
    refine sum_congr rfl fun p _ => sum_congr rfl fun z _ => ?_
    by_cases hp : shiftGcd p ∣ a <;> by_cases hz : shiftGcd z ∣ a <;> simp [hp,hz]
  have hmain : ∑ p ∈ S, w p / d p ≤ C := by
    simp only [S,w,d,sum_product,shift_main]
    exact h.fourth
  have herr : ∑ p ∈ S, |w p| ≤ (R:ℝ)^4 := by
    simp only [S,w,sum_product,abs_mul,← sum_mul,← mul_sum]
    rw [← sq, show 4 = (2:ℕ)*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h.shift_mass 2
  simp_rw [hsum]
  exact (divisor_average S d w hd x T).trans
    (add_le_add (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)) herr)

theorem Majorant.shift_square {A : ℕ} (h : Majorant R c C) (hA : R^4 ≤ A) :
    ∑ a ∈ Icc 1 A, (shiftDensity R c a)^2 ≤ (C+1)*A := by
  have he := h.shift_interval 0 A
  rw [zero_add, show Ioc 0 A = Icc 1 A by ext; simp only [mem_Icc, mem_Ioc]; omega] at he
  exact he.trans (by linarith only [show (R:ℝ)^4 ≤ A by exact_mod_cast hA])

#print axioms shift_main
#print axioms Majorant.shift_square

end Erdos470.Elementary
end
