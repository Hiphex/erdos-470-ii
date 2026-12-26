module

public import Weird470.FejerKernel

/-!
# An elementary square mean for the divisor function

Expand the two divisor counts and sum first over multiples of their
least common multiple. The gcd identity reduces the answer to three
harmonic sums.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice

variable {Q X r d e : ℕ}

private lemma harmonic_multiples (hQ : Q ≤ 2*X+2) (hr : 1 ≤ r) :
    ∑ d ∈ Icc 1 Q with r ∣ d, (d:ℝ)⁻¹ ≤ (r:ℝ)⁻¹ * logScale X := by
  let s := (Icc 1 Q).filter (r ∣ ·)
  have inj : Set.InjOn (fun d => d/r) s := by
    intro i hi j hj he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (r * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
  have him (d : ℕ) (hd : d ∈ s) : d/r ∈ Icc 1 Q := by
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    obtain ⟨hp,hq⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd') hr,(Nat.div_le_self _ _).trans hq⟩
  have he (d : ℕ) (hd : d ∈ s) : (d:ℝ)⁻¹ = (r:ℝ)⁻¹ * (↑(d/r):ℝ)⁻¹ := by
    rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (mem_filter.mp hd).2]
  rw [sum_congr (s₁ := s) rfl he,← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_injective_nat (f := fun i => (i:ℝ)⁻¹)
    (fun d => d/r) him inj (fun _ _ => by positivity)).trans (sum_reciprocals hQ)) (by positivity)

private lemma gcd_totients (hd : d ∈ Icc 1 Q) (e : ℕ) :
    ((d.gcd e):ℝ) =
      ∑ r ∈ Icc 1 Q, if r ∣ d ∧ r ∣ e then (r.totient:ℝ) else 0 := by
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have hg : 0 < d.gcd e := Nat.gcd_pos_of_pos_left _ hd₁
  have hgQ : d.gcd e ≤ Q := (Nat.gcd_le_left _ hd₁).trans hd₂
  have hs : (Icc 1 Q).filter (· ∣ d.gcd e) = (d.gcd e).divisors := by
    ext i
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,hg.ne'⟩
    · rintro ⟨hi,hn⟩
      exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hi,hn⟩),
        (Nat.le_of_dvd hg hi).trans hgQ⟩,hi⟩
  simp only [← Nat.dvd_gcd_iff]
  rw [← sum_filter,hs,← Nat.cast_sum,Nat.sum_totient]

private lemma inverse_lcm (hd : d ∈ Icc 1 Q) (he : e ∈ Icc 1 Q) :
    (↑(d.lcm e):ℝ)⁻¹ =
      ∑ r ∈ Icc 1 Q, if r ∣ d ∧ r ∣ e then
        (r.totient:ℝ) * ((d:ℝ)⁻¹ * (e:ℝ)⁻¹) else 0 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
  have he' : 0 < (e:ℝ) := by exact_mod_cast (mem_Icc.mp he).1
  have hl : 0 < (↑(d.lcm e):ℝ) :=
    by exact_mod_cast Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
  have hde : (↑(d.gcd e):ℝ)*↑(d.lcm e) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
  rw [show (↑(d.lcm e):ℝ)⁻¹ =
    (↑(d.gcd e):ℝ) * ((d:ℝ)⁻¹*(e:ℝ)⁻¹) by field_simp; linarith only [hde]]
  rw [gcd_totients hd e, sum_mul]
  simp only [ite_mul,zero_mul]

private lemma sum_inverse_lcm (hQ : Q ≤ 2*X+2) :
    ∑ d ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, (↑(d.lcm e):ℝ)⁻¹ ≤ (logScale X)^3 := by
  have hlog := logScale_pos X
  calc
    _ = ∑ d ∈ Icc 1 Q, ∑ r ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q,
        if r ∣ d ∧ r ∣ e then (r.totient:ℝ) * ((d:ℝ)⁻¹*(e:ℝ)⁻¹) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ he => inverse_lcm hd he
    _ = ∑ r ∈ Icc 1 Q, (r.totient:ℝ) * (∑ d ∈ Icc 1 Q with r ∣ d, (d:ℝ)⁻¹)^2 := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sq,sum_filter,sum_mul_sum]
      simp only [mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases hd : r ∣ d <;> by_cases he : r ∣ e <;> simp [hd,he]
    _ ≤ ∑ r ∈ Icc 1 Q, (r:ℝ)⁻¹ * (logScale X)^2 := by
      refine sum_le_sum fun r hr => ?_
      have hp : 0 < (r:ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
      have h₁ : (r.totient:ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
      have h₂ := harmonic_multiples hQ (mem_Icc.mp hr).1
      exact (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 2) (sq_nonneg _)
        hp.le).trans_eq (by field_simp)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (sum_reciprocals hQ) (sq_nonneg _)).trans_eq (by ring)

private lemma divisor_count {q : ℕ} (hq : q ∈ Icc 1 Q) :
    (q.divisors.card:ℝ) = ∑ d ∈ Icc 1 Q, if d ∣ q then (1:ℝ) else 0 := by
  obtain ⟨hp,hu⟩ := mem_Icc.mp hq
  have hs : (Icc 1 Q).filter (· ∣ q) = q.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,Nat.ne_of_gt hp⟩
    · rintro ⟨hd,hn⟩
      exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hn⟩),
        (Nat.le_of_dvd hp hd).trans hu⟩,hd⟩
  rw [sum_boole,hs]

theorem divisor_square_sum (hQ : Q ≤ 2*X+2) :
    ∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^2 ≤ Q * (logScale X)^3 := by
  have he : ∀ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^2 =
      ∑ d ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, if d.lcm e ∣ q then (1:ℝ) else 0 := by
    intro q hq
    rw [divisor_count hq,sq,sum_mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ q <;> by_cases he : e ∣ q <;> simp [Nat.lcm_dvd_iff,hd,he]
  rw [sum_congr rfl he,sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_inverse_lcm hQ) (Nat.cast_nonneg Q))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [sum_boole,show Icc 1 Q = Ioc 0 Q by ext; simp only [mem_Icc,mem_Ioc]; omega,
    Nat.Ioc_filter_dvd_card_eq_div,← div_eq_mul_inv]
  exact Nat.cast_div_le


end Erdos470.Elementary
end
