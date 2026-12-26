import KernelWave
import PaddedWindow

open Finset PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Smoothing

/-! # The fixed window for the bilinear estimate -/

variable {X H A B n : ℕ} {w : ℕ → ℝ} {P Q E : ℝ}

def masked (X H A : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ∈ centers X H then fluct X H A w n else 0

theorem masked_bound (hw : Kernel A w) (hs : Scale X H A) (n : ℕ) :
    |masked X H A w n| ≤ 192 := by
  unfold masked
  split
  · exact fluct_bound hw hs ‹_›
  · norm_num

theorem test_shift (X H A : ℕ) (w : ℕ → ℝ) (n : ℕ) :
    test X H A w n = ∑ i ∈ range (A+1), w i * masked X H A w (n+i) := by
  simp only [test,entry,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold masked
  by_cases hy : n+i ∈ centers X H
  · rw [sum_eq_single_of_mem (n+i) hy,if_pos rfl,if_pos hy,mul_comm]
    intro y _ hne
    rw [if_neg (Ne.symm hne),mul_zero]
  · rw [if_neg hy,mul_zero]
    apply sum_eq_zero
    intro y h
    rw [if_neg (show n+i ≠ y by rintro rfl; contradiction),mul_zero]

theorem test_support (hs : Scale X H A) (hn : test X H A w n ≠ 0) :
    n ∈ outer X H := by
  have hx := hs.large
  have ha := hs.width
  by_contra h
  apply hn
  unfold test
  refine sum_eq_zero fun y hy => mul_eq_zero_of_right _ ?_
  by_contra he
  have ⟨hny,hyn⟩ := entry_support he
  simp only [outer,centers,mem_Icc] at h hy
  omega

theorem test_triangle (hA : 2*B ≤ A+2) (n : ℕ) :
    test X H A (triangle B) n =
    (∑ j ∈ range B, ∑ k ∈ range B, masked X H A (triangle B) (n+j+k)) /
      ((B:ℝ)*B) := by
  let F := masked X H A (triangle B)
  rw [test_shift]
  change (∑ i ∈ range (A+1), triangle B i * F (n+i)) = _
  unfold triangle
  simp only [div_mul_eq_mul_div, ← sum_div,sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hj hk
  have hi : j+k ∈ range (A+1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem (j+k) hi]
  · rw [if_pos rfl,one_mul,add_assoc]
    rfl
  · intro i _ hne
    rw [if_neg hne,zero_mul]

theorem box_diff (F : ℕ → ℝ) (B n j : ℕ) :
    (∑ k ∈ range B, F (n+1+j+k)) - (∑ k ∈ range B, F (n+j+k)) =
        F (n+j+B) - F (n+j) := by
  rw [← sum_sub_distrib]
  have hh := sum_range_sub (fun k => F (n+j+k)) B
  simpa only [Nat.add_zero,show ∀ k, n+j+(k+1)=n+1+j+k from fun k => by omega] using hh

theorem test_diff (hs : Scale X H A) (hb : 0 < B) (ha : 2*B ≤ A+2)
    (ha' : A+1 ≤ 3*B) (n : ℕ) :
    |test X H A (triangle B) (n+1) - test X H A (triangle B) n| ≤ 384/(B:ℝ) := by
  have hw := triangle_kernel hb ha ha'
  have hh := masked_bound hw hs
  rw [test_triangle ha, test_triangle ha, ← sub_div, ← sum_sub_distrib]
  simp_rw [box_diff]
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < B*(B:ℝ))]
  let F := masked X H A (triangle B)
  calc
    _ ≤ (∑ j ∈ range B, |F (n+j+B) - F (n+j)|) / ((B:ℝ)*B) :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (∑ _j ∈ range B, (384:ℝ)) / ((B:ℝ)*B) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro j _
      exact (abs_sub _ _).trans ((add_le_add (hh (n+j+B)) (hh (n+j))).trans (by norm_num))
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp

theorem test_window (hs : Scale X H A) (hx : 3*H < X)
    (hb : 0 < B) (ha : 2*B ≤ A+2) (ha' : A+1 ≤ 3*B) :
    Window X (3*H) (test X H A (triangle B)) 192 (384/(B:ℝ)) := by
  exact ⟨hx,by norm_num,by positivity,fun _ h => test_support hs h,
    test_bound (triangle_kernel hb ha ha') hs, test_diff hs hb ha ha'⟩

theorem PrimeWaves.window_quadratic {N : ℕ} {p : Parameters} {δ : ℝ}
    (hp : PrimeWaves X H A (X-3*H) P Q E)
    (hw : Kernel A w) (hs : Scale X H A)
    (hp' : p.num/(2*(X:ℝ)) ≤ P) (hq : p.chirpFreq/N + 2*P*A ≤ Q)
    (hδ : E ≤ N*δ) :
    ∀ α β : ℝ, |α| ≤ p.num/(2*(X:ℝ)) → |β| ≤ p.chirpFreq/N →
      ‖quadWave X (3*H) (test X H A w) α β‖ ≤ N * δ := by
  intro α β ha hb
  exact (hp.quadratic_test (α := α) (β := β) hw hs (ha.trans hp')
    ((add_le_add_left hb _).trans hq)).trans hδ

theorem PrimeWaves.central {N : ℕ} [NeZero N] {p : Parameters} {δ : ℝ}
    (hp : PrimeWaves X H A (X-3*H) P Q E)
    (hs : Scale X H A) (hx : 3*H < X) (hb : 0 < B) (ha : 2*B ≤ A+2)
    (ha' : A+1 ≤ 3*B) (hN : 2*(3*H) < N)
    (hp' : p.num/(2*(X:ℝ)) ≤ P) (hq : p.chirpFreq/N + 2*P*A ≤ Q)
    (hδ : E ≤ N*δ) :
    CentralBound p X (pad N X (3*H) (test X H A (triangle B))) δ := by
  exact (test_window hs hx hb ha ha').central_of_quadWave hN p
    (hp.window_quadratic (triangle_kernel hb ha ha') hs hp' hq hδ)

#print axioms test_diff
#print axioms test_window
#print axioms PrimeWaves.window_quadratic
#print axioms PrimeWaves.central

end Erdos470.Smoothing
end
