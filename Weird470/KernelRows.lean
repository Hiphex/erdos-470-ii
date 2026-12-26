module

public import Weird470.ShiftDensity

/-!
# Geometric sums for a weighted rectangle

Control the absolute row sums of the Gram matrix away from the
near-rational alternative. Taking differences removes both shift
weights from the geometric sum.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic PrimeReduction.Lattice

variable {A B : ℕ} {T θ : ℝ} {s : Finset ℕ}

def gram (B : ℕ) (x : ℝ) := ‖∑ n ∈ Icc 1 B, phase ((n:ℝ)*x)‖

theorem gram_nonneg (B : ℕ) (x : ℝ) : 0 ≤ gram B x := norm_nonneg _

theorem gram_le (B : ℕ) (x : ℝ) : gram B x ≤ B := by
  unfold gram
  exact (norm_sum_le _ _).trans_eq (by simp [Nat.card_Icc])

theorem gram_neg (B : ℕ) (x : ℝ) : gram B (-x) = gram B x := by
  simp only [gram, mul_neg, phase_neg, ← map_sum, Complex.norm_conj]

private lemma gram_sparse (hT : 0 < T) (hB : 0 < (B:ℝ))
    (hcard : (((Icc 1 A).filter fun (a : ℕ) => gap (a*θ) ≤ T/B).card:ℝ) ≤ A/T) :
    ∑ j ∈ Icc 1 A, gram B (j*θ) ≤ 2*A*B/T := by
  let P (j : ℕ) := gap (j*θ) ≤ T/B
  have hsmall (j : ℕ) (h : ¬P j) : gram B (j*θ) ≤ B/T := by
    have hh : T/B ≤ gap (j*θ) := le_of_not_ge h
    have he : Icc 1 B = Ico 1 (B+1) := by ext; simp only [mem_Icc,mem_Ico]; omega
    have hg : gram B (j*θ) * (2 * gap (j*θ)) ≤ 1 := by
      rw [gram,he]
      exact geom_interval _ _ _
    have hh' : T/B ≤ 2 * gap (j*θ) := by linarith [gap_nonneg (j*θ)]
    have hle := (mul_le_mul_of_nonneg_left hh' (gram_nonneg _ _)).trans hg
    field_simp at hle ⊢
    exact hle
  have hl : ∑ j ∈ Icc 1 A with P j, gram B (j*θ) ≤ A/T * B := by
    apply (sum_le_card_nsmul _ _ _ (fun (j : ℕ) _ => gram_le B (j*θ))).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hB.le
  have hr : ∑ j ∈ Icc 1 A with ¬P j, gram B (j*θ) ≤ A * (B/T) := by
    apply (sum_le_card_nsmul _ _ (B/T) fun j hj => hsmall j (mem_filter.mp hj).2).trans
    rw [nsmul_eq_mul]
    have h₀ : ((Icc 1 A).filter fun j => ¬P j).card ≤ A := by
      simpa [Nat.card_Icc] using card_filter_le (Icc 1 A) (fun j => ¬P j)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₀) (by positivity)
  rw [← sum_filter_add_sum_filter_not (Icc 1 A) P]
  exact (add_le_add hl hr).trans_eq (by ring)

private lemma diff_row (hs : s ⊆ Icc 1 A) {i : ℕ} (hi : i ∈ s) (B : ℕ) (θ : ℝ) :
    ∑ k ∈ s, gram B (((i:ℝ)-k)*θ) ≤
      2 * (B + ∑ j ∈ Icc 1 A, gram B (j*θ)) := by
  let G (j : ℕ) := gram B (j*θ)
  let t := insert 0 (Icc 1 A)
  have hG : ∑ j ∈ t, G j ≤ B + ∑ j ∈ Icc 1 A, gram B (j*θ) := by
    rw [show t = insert 0 (Icc 1 A) from rfl, sum_insert (by simp)]
    exact add_le_add (gram_le _ _) (le_refl _)
  have hi' := (mem_Icc.mp (hs hi)).2
  rw [← sum_filter_add_sum_filter_not s (fun k => k ≤ i), two_mul]
  apply add_le_add
  · apply le_trans _ hG
    apply le_trans _ (sum_injective_nat (f := G) (s := s.filter fun k => k ≤ i)
      (t := t) (fun k => i-k) ?_ ?_ (fun _ _ => gram_nonneg _ _))
    · refine sum_le_sum fun k hk => ?_
      simp only [G, Nat.cast_sub (mem_filter.mp hk).2, le_refl]
    · intro k hk
      rw [show t = insert 0 (Icc 1 A) from rfl,mem_insert,mem_Icc]
      omega
    · intro k hk l hl he
      simp only [mem_coe,mem_filter] at hk hl
      dsimp at he
      omega
  · apply le_trans _ hG
    apply le_trans _ (sum_injective_nat (f := G) (s := s.filter fun k => ¬k ≤ i)
      (t := t) (fun k => k-i) ?_ ?_ (fun _ _ => gram_nonneg _ _))
    · refine sum_le_sum fun k hk => ?_
      have hik : i ≤ k := (lt_of_not_ge (mem_filter.mp hk).2).le
      simp only [G, Nat.cast_sub hik, ← neg_sub (k:ℝ) (i:ℝ), neg_mul, gram_neg, le_refl]
    · intro k hk
      have := (mem_Icc.mp (hs (mem_filter.mp hk).1)).2
      rw [show t = insert 0 (Icc 1 A) from rfl,mem_insert,mem_Icc]
      omega
    · intro k hk l hl he
      simp only [mem_coe,mem_filter] at hk hl
      dsimp at he
      omega

theorem gram_alternative (hT : 1 ≤ T) (hA : 2*T ≤ A) (hB : 12*T^3 ≤ B)
    (hs : s ⊆ Icc 1 A) (θ : ℝ) :
    (∀ i ∈ s, ∑ k ∈ s, gram B (((i:ℝ)-k)*θ) ≤ 6*A*B/T) ∨
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 2*T ∧ ∃ p : ℤ, |(q:ℝ)*θ-p| ≤ 24*T^3/((A:ℝ)*B) := by
  let hits := (Icc 1 A).filter fun (i : ℕ) => gap (i*θ) ≤ T/B
  rcases le_or_gt (hits.card:ℝ) (A/T) with hsmall|hlarge
  · left
    intro i hi
    have ht := zero_lt_one.trans_le hT
    have hb : 0 < (B:ℝ) := lt_of_lt_of_le (by positivity) hB
    apply (diff_row hs hi B θ).trans
    have hg := gram_sparse ht hb hsmall
    have he : (B:ℝ) ≤ (A:ℝ)*B/T := by
      rw [le_div_iff₀ ht,mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hb.le
    linarith only [he,hg,show 6*(A:ℝ)*B/T = 3*(2*A*B/T) by ring,
      show 2*(A:ℝ)*B/T = 2*(A*B/T) by ring]
  · exact Or.inr (dense_hits hT hA hB (filter_subset _ _) hlarge
      (fun _ hi => (mem_filter.mp hi).2))


end Erdos470.Elementary
end
