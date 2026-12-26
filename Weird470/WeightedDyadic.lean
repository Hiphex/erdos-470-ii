module

public import Weird470.WeightedFourth
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dyadic split with coefficient majorants

Each product is assigned to a half with one factor at most √(X+H).
Only that factor is subdivided.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction

variable {X H U : ℕ} {g a b w : ℕ → ℝ}
variable {E : ℝ}

private lemma dyadic_abs_le (lo : ℕ) (f : ℕ → ℝ)
    (h : ∀ M, lo ≤ M → |∑ m ∈ Ico M (2*M), f m| ≤ E) (D : ℕ) :
    |∑ m ∈ Ico lo (2^D * lo), f m| ≤ D * E := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h₁ : lo ≤ 2^D * lo := Nat.le_mul_of_pos_left lo (by positivity)
    have h₂ : 2^D * lo ≤ 2 * (2^D * lo) := by omega
    rw [show 2^(D+1)*lo = 2*(2^D*lo) by ring, ← sum_Ico_consecutive f h₁ h₂,
      Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (h _ h₁))

private def low (L : ℕ) (a : ℕ → ℝ) (m : ℕ) := if m ≤ L then a m else 0

private def high (L : ℕ) (a : ℕ → ℝ) (m : ℕ) := if L < m then a m else 0

private lemma low_bound (L : ℕ) (ha : ∀ m, |a m| ≤ w m) (m : ℕ) :
    |low L a m| ≤ w m := by
  unfold low
  split
  · exact ha _
  · rw [abs_zero]; exact (abs_nonneg _).trans (ha m)

private lemma high_bound (L : ℕ) (ha : ∀ m, |a m| ≤ w m) (m : ℕ) :
    |high L a m| ≤ w m := by
  unfold high
  split
  · exact ha _
  · rw [abs_zero]; exact (abs_nonneg _).trans (ha m)

private lemma one_side {D : ℕ} (hD : X+H < 2^D * (U+1)) (hE : 0 ≤ E)
    (ha : ∀ m, |a m| ≤ w m) (hb : ∀ n, |b n| ≤ w n)
    (hblock : ∀ M, U < M → M ≤ (X+H).sqrt → ∀ c d : ℕ → ℝ,
      (∀ m, |c m| ≤ w m) → (∀ n, |d n| ≤ w n) →
      |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), c m * d n * productWeight X H g m n| ≤ E) :
    |∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H),
     low (X+H).sqrt a m * b n * productWeight X H g m n| ≤ D * E := by
  let f (m : ℕ) := ∑ n ∈ Icc 1 (X+H),
      low (X+H).sqrt a m * high U b n * productWeight X H g m n
  have he : (∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H),
       low (X+H).sqrt a m * b n * productWeight X H g m n) =
      ∑ m ∈ Ico (U+1) (2^D * (U+1)), f m := by
    calc
      _ = ∑ m ∈ Icc (U+1) (X+H), f m := by
        refine sum_congr rfl fun m _ => ?_
        unfold f
        simp only [high, mul_ite, ite_mul, zero_mul, mul_zero, ← sum_filter]
        have hset : (Icc 1 (X+H)).filter (U < ·) = Icc (U+1) (X+H) := by
          ext n
          simp only [mem_filter, mem_Icc]
          omega
        rw [hset]
      _ = _ := by
        apply sum_subset
        · intro m hm
          obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
          exact mem_Ico.mpr ⟨hlo,hhi.trans_lt hD⟩
        · intro m hm hnm
          simp only [mem_Icc,mem_Ico] at hm hnm
          have hs := Nat.sqrt_le_self (X+H)
          have hbig : ¬m ≤ (X+H).sqrt := by omega
          simp [f, low, hbig]
  rw [he]
  apply dyadic_abs_le
  intro M hM
  by_cases hsmall : M ≤ (X+H).sqrt
  · exact hblock M hM hsmall _ _ (low_bound _ ha) (high_bound _ hb)
  · have hzero : ∑ m ∈ Ico M (2*M), f m = 0 := by
      refine sum_eq_zero fun m hm => ?_
      have hbig : ¬m ≤ (X+H).sqrt := hsmall ∘ (mem_Ico.mp hm).1.trans
      simp [f, low, hbig]
    rwa [hzero, abs_zero]

private lemma split_entry (X H : ℕ) (g a b : ℕ → ℝ) (m n : ℕ) :
    a m * b n * productWeight X H g m n =
    low (X+H).sqrt a m * b n * productWeight X H g m n +
    low (X+H).sqrt b n * high (X+H).sqrt a m * productWeight X H g n m := by
  rw [productWeight_comm X H g n m]
  by_cases hm : m ≤ (X+H).sqrt
  · simp [low, high, hm, not_lt_of_ge hm]
  by_cases hn : n ≤ (X+H).sqrt
  · simp [low, high, hm, hn, lt_of_not_ge hm, mul_comm]
  have hz : productWeight X H g m n = 0 := by
    apply by_contradiction
    intro h
    have hmn := (mem_Icc.mp (productWeight_support h)).2
    exact (Nat.lt_succ_sqrt (X+H)).not_ge
      ((Nat.mul_le_mul (show (X+H).sqrt.succ ≤ m by omega)
        (show (X+H).sqrt.succ ≤ n by omega)).trans hmn)
  simp [hz]

/-- Only the shorter factor needs subdivision. The second coefficient
in each block may be arbitrary on the entire positive interval. -/
theorem weighted_of_blocks {D : ℕ} (hD : X+H < 2^D * (U+1)) (hE : 0 ≤ E)
    (hblock : ∀ M, U < M → M ≤ (X+H).sqrt → ∀ c d : ℕ → ℝ,
      (∀ m, |c m| ≤ w m) → (∀ n, |d n| ≤ w n) →
      |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), c m * d n * productWeight X H g m n| ≤ E) :
    WeightedBilinear X H U g w (2 * D * E) := by
  intro c d hc hd
  have h₁ := one_side hD hE hc hd hblock
  have h₂ := one_side hD hE hd (high_bound (X+H).sqrt hc) hblock
  rw [mul_assoc, two_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add h₁ h₂))
  rw [sum_comm (f := fun n m => low (X+H).sqrt d n * high (X+H).sqrt c m *
    productWeight X H g n m)]
  simp only [← sum_add_distrib, sum_filter]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [← split_entry]
  simp only [productWeight, mul_ite, mul_zero]

theorem depth_log (hx : 3 ≤ X) (hh : H ≤ X) :
    (Nat.log 2 (X+H):ℝ)+1 ≤ 5*Real.log X := by
  let n := Nat.log 2 (X+H)
  have hX : (0:ℝ) < X := by positivity
  have h1 : (2:ℝ)^n ≤ 2*(X:ℝ) := by
    have h := Nat.pow_log_le_self 2 (show X+H ≠ 0 by omega)
    exact_mod_cast (h.trans (by omega : X+H ≤ 2*X))
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul (by norm_num) hX.ne'] at hlog
  have h3 := Real.log_le_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ) ≤ X by exact_mod_cast hx)
  change (n:ℝ)+1 ≤ 5*Real.log X
  linarith only [hlog,h3,Real.log_two_lt_d9,Real.log_three_gt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem weighted_of_blocks_log (hx : 3 ≤ X) (hh : H ≤ X) (hE : 0 ≤ E)
    (hblock : ∀ M, U < M → M ≤ (X+H).sqrt → ∀ c d : ℕ → ℝ,
      (∀ m, |c m| ≤ w m) → (∀ n, |d n| ≤ w n) →
      |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), c m * d n * productWeight X H g m n| ≤ E) :
    WeightedBilinear X H U g w (10 * E * Real.log X) := by
  have hD := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X+H)).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos U))
  apply (weighted_of_blocks hD hE hblock).mono
  rw [Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (depth_log hx hh)
    (by norm_num : (0:ℝ) ≤ 2)) hE).trans_eq (by ring)


end Erdos470.Elementary
end
