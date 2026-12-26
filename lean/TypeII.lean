import PrimeReduction

/-!
# Removing the least-prime comparison without Fourier analysis

A coefficient-independent real bilinear estimate passes to matched labels
at no cost, by averaging the original sum and a parity-twisted sum. For an
ordered comparison of labels, deleting one binary digit produces one
correction for matched labels. This gives a loss linear in the bit length.
-/

open Finset
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace PrimeReduction

/-- The two coefficients vary independently over all bounded real sequences.
Only products in the fixed, closed support interval contribute. -/
def BilinearBound (X H U : ℕ) (g : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ 1) →
    |∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H) with
       m*n ∈ Icc (X-H) (X+H), a m * b n * g (m*n)| ≤ E

namespace BinaryComparison

/-- A uniform bound for the rectangular bilinear form with kernel w. -/
def Bound (s t : Finset ℕ) (w : ℕ → ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ 1) →
    |∑ m ∈ s, ∑ n ∈ t, a m * b n * w m n| ≤ E

variable {s t : Finset ℕ} {w : ℕ → ℕ → ℝ} {E : ℝ} {k : ℕ}
    {u v : ℕ → ℕ} {a b : ℕ → ℝ}

private def twist (u : ℕ → ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if u m % 2 = 0 then a m else - a m

private lemma twist_le (u : ℕ → ℕ) (ha : ∀ m, |a m| ≤ 1) (m : ℕ) :
    |twist u a m| ≤ 1 := by
  unfold twist
  split <;> simpa using ha m

private lemma diagonal_step (u v : ℕ → ℕ) (a b : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (m n : ℕ) :
    2 * (if u m = v n then a m * b n * w m n else 0) =
      (if u m / 2 = v n / 2 then a m * b n * w m n else 0) +
      (if u m / 2 = v n / 2 then twist u a m * twist v b n * w m n else 0) := by
  unfold twist
  split_ifs <;> first | omega | ring

/-- A mask selecting equal labels preserves the same bound. -/
theorem diagonal (h : Bound s t w E) (hu : ∀ m ∈ s, u m < 2^k)
    (hv : ∀ n ∈ t, v n < 2^k)
    (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    |∑ m ∈ s, ∑ n ∈ t, if u m = v n then a m * b n * w m n else 0| ≤ E := by
  induction k generalizing u v a b with
  | zero =>
    refine le_trans (le_of_eq (congrArg abs ?_)) (h a b ha hb)
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => if_pos ?_
    have hm' := hu m hm
    have hn' := hv n hn
    simp only [pow_zero] at hm' hn'
    omega
  | succ k ih =>
    have hu' : ∀ m ∈ s, u m / 2 < 2^k := by
      intro m hm
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hu m hm
    have hv' : ∀ n ∈ t, v n / 2 < 2^k := by
      intro n hn
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hv n hn
    have h₁ := ih (u := fun m => u m / 2) (v := fun n => v n / 2) hu' hv' ha hb
    have h₂ := ih (u := fun m => u m / 2) (v := fun n => v n / 2) hu' hv'
      (twist_le u ha) (twist_le v hb)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
    rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num), ← abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num),
      two_mul E]
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => diagonal_step u v a b w m n



private lemma ordered_step (u v : ℕ → ℕ) (a b : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (m n : ℕ) :
    (if u m ≤ v n then a m * b n * w m n else 0) =
      (if u m / 2 ≤ v n / 2 then a m * b n * w m n else 0) -
      (if u m / 2 = v n / 2 then
        (if u m % 2 = 0 then 0 else a m) * (if v n % 2 = 0 then b n else 0) * w m n
       else 0) := by
  split_ifs <;> first | omega | ring

/-- Ordering k-bit labels costs at most k + 1 copies of the bound. -/
theorem ordered (h : Bound s t w E) (hu : ∀ m ∈ s, u m < 2^k)
    (hv : ∀ n ∈ t, v n < 2^k)
    (ha : ∀ m, |a m| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    |∑ m ∈ s, ∑ n ∈ t, if u m ≤ v n then a m * b n * w m n else 0| ≤
      ((k:ℝ)+1) * E := by
  induction k generalizing u v with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul]
    refine le_trans (le_of_eq (congrArg abs ?_)) (h a b ha hb)
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => if_pos ?_
    have hm' := hu m hm
    simp only [pow_zero] at hm'
    omega
  | succ k ih =>
    have hu' : ∀ m ∈ s, u m / 2 < 2^k := by
      intro m hm
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hu m hm
    have hv' : ∀ n ∈ t, v n / 2 < 2^k := by
      intro n hn
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hv n hn
    have ha' : ∀ m, |if u m % 2 = 0 then 0 else a m| ≤ (1:ℝ) := by
      intro m
      split
      · simp
      · exact ha m
    have hb' : ∀ n, |if v n % 2 = 0 then b n else 0| ≤ (1:ℝ) := by
      intro n
      split
      · exact hb n
      · simp
    have h₁ := ih (u := fun m => u m / 2) (v := fun n => v n / 2) hu' hv'
    have h₂ := diagonal (k := k) (u := fun m => u m / 2) (v := fun n => v n / 2)
      (a := fun m => if u m % 2 = 0 then 0 else a m)
      (b := fun n => if v n % 2 = 0 then b n else 0) h hu' hv' ha' hb'
    rw [Nat.cast_succ, add_mul _ 1 E, one_mul]
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans (add_le_add h₁ h₂))
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => ordered_step u v a b w m n

end BinaryComparison


/-- The least-prime constraint costs one plus the bit length of X+H.
The cutoff on the complementary part of q goes into the first coefficient. -/
theorem typeII_le_of_bilinear {X H U : ℕ} {g : ℕ → ℝ} {E : ℝ}
    (h : BilinearBound X H U g E) :
    |typeII X H U g| ≤ ((Nat.log 2 (X+H) : ℝ) + 2) * E := by
  let s := Icc (U+1) (X+H)
  let w (m n : ℕ) := if m*n ∈ Icc (X-H) (X+H) then g (m*n) else 0
  let a (m : ℕ) : ℝ := if m / m.minFac ≤ U then (μ m : ℝ) else 0
  let b (_ : ℕ) : ℝ := 1
  have hbound : BinaryComparison.Bound s s w E := by
    intro c d hc hd
    simpa only [s, w, sum_filter, mul_ite, mul_zero] using h c d hc hd
  have hbits : ∀ m ∈ s, m.minFac < 2 ^ (Nat.log 2 (X+H)).succ := by
    intro m hm
    obtain ⟨hl,hh⟩ := mem_Icc.mp hm
    exact ((Nat.minFac_le (by omega : 0 < m)).trans hh).trans_lt
      (Nat.lt_pow_succ_log_self (by decide) (X+H))
  have ha : ∀ m, |a m| ≤ 1 := by
    intro m
    unfold a
    split
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
    · simp
  have hb : ∀ n, |b n| ≤ 1 := by simp [b]
  have ht := BinaryComparison.ordered (k := (Nat.log 2 (X+H)).succ)
    (u := Nat.minFac) (v := Nat.minFac) hbound hbits hbits ha hb
  rw [Nat.cast_succ, add_assoc, one_add_one_eq_two] at ht
  refine le_trans (le_of_eq (congrArg abs ?_)) ht
  rw [typeII, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  simp only [a, b, w, s, sum_filter, mul_sum]
  split
  · refine sum_congr rfl fun n _ => ?_
    by_cases hcmp : m.minFac ≤ n.minFac <;> simp [hcmp, mul_ite]
  · simp

/-- The weighted bound using independent, unrestricted bilinear coefficients. -/
theorem weighted_bound_of_bilinear {X H U L z D : ℕ} {K E1 E2 : ℝ} {g : ℕ → ℝ}
    (hK : 0 ≤ K) (hg : ∀ n ∈ Icc (X-H) (X+H), |g n| ≤ K)
    (hu : 1 ≤ U) (hL : U < L^2) (hx : L * U^2 ≤ X-H)
    (hz : 1 ≤ z) (hzL : z < L) (hz4 : z^4 ≤ L)
    (hH : z^4 * U ≤ H) (hD : U < 2^D * L)
    (h1 : typeI X H U g ≤ E1) (h2 : BilinearBound X H U g E2) :
    |∑ p ∈ Icc (X-H) (X+H) with Nat.Prime p, g p| ≤
    E1 + ((Nat.log 2 (X+H) : ℝ)+2) * E2 + 128 * K * H * D / (Real.log ((z:ℝ)+1))^2 :=
  weighted_bound hK hg hu hL hx hz hzL hz4 hH hD h1 (typeII_le_of_bilinear h2)

#print axioms BinaryComparison.diagonal
#print axioms BinaryComparison.ordered
#print axioms typeII_le_of_bilinear
#print axioms weighted_bound_of_bilinear

end PrimeReduction
end
