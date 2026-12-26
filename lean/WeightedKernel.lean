import KernelRows

/-!
# Bilinear exponential sums with two square-summable shift weights

The shift weights need no Fourier decay. A symmetric row-sum bound on
the Gram matrix suffices, so their mean squares are the only input.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic

variable {A B : ℕ} {P D θ : ℝ} {s : Finset ℕ} {α β : ℕ → ℝ}

def ShiftWeight (A : ℕ) (P : ℝ) (α : ℕ → ℝ) : Prop :=
  ∑ i ∈ Icc 1 A, (α i)^2 ≤ P*A

theorem ShiftWeight.squares (hw : ShiftWeight A P α) (hs : s ⊆ Icc 1 A) :
    ∑ i ∈ s, (α i)^2 ≤ P*A :=
  (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans hw

theorem ShiftWeight.local_sq (hw : ShiftWeight A P α) (hs : s ⊆ Icc 1 A) :
    (∑ i ∈ s, |α i|)^2 ≤ s.card*(P*A) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |α i|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hw.squares hs) (by positivity))

theorem ShiftWeight.total (hw : ShiftWeight A P α) (hp : 1 ≤ P) (hs : s ⊆ Icc 1 A) :
    ∑ i ∈ s, |α i| ≤ P*A := by
  have hp0 := zero_lt_one.trans_le hp
  have hc : (s.card:ℝ) ≤ P*A := by
    have hca : s.card ≤ A := by simpa [Nat.card_Icc] using card_le_card hs
    exact (Nat.cast_le.mpr hca).trans (le_mul_of_one_le_left (by positivity) hp)
  exact le_of_sq_le_sq ((hw.local_sq hs).trans ((mul_le_mul_of_nonneg_right hc
    (by positivity)).trans_eq (sq _).symm)) (by positivity)

def wKernel (α β : ℕ → ℝ) (s : Finset ℕ) (B : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ s, ∑ b ∈ Icc 1 B, (α a:ℂ) * β b * phase ((b:ℝ)*(a*θ))

private def col (α : ℕ → ℝ) (s : Finset ℕ) (θ : ℝ) (b : ℕ) : ℂ :=
  ∑ a ∈ s, (α a:ℂ) * phase ((b:ℝ)*(a*θ))

private lemma kernel_cs (hw : ShiftWeight B P β) (α : ℕ → ℝ) (s : Finset ℕ) (θ : ℝ) :
    ‖wKernel α β s B θ‖^2 ≤ (P*B) * ∑ b ∈ Icc 1 B, ‖col α s θ b‖^2 := by
  have he : wKernel α β s B θ =
      ∑ b ∈ Icc 1 B, (β b:ℂ) * col α s θ b := by
    rw [wKernel, sum_comm]
    simp only [col, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp only [sq_abs]
  exact mul_le_mul_of_nonneg_right hw (sum_nonneg (fun _ _ => sq_nonneg _))

private lemma col_sq (α : ℕ → ℝ) (s : Finset ℕ) (B : ℕ) (θ : ℝ) :
    ∑ b ∈ Icc 1 B, ‖col α s θ b‖^2 ≤
      ∑ i ∈ s, ∑ k ∈ s, |α i| * |α k| * gram B (((i:ℝ)-k)*θ) := by
  have he : ((∑ b ∈ Icc 1 B, ‖col α s θ b‖^2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ k ∈ s, (α i:ℂ) * α k *
        ∑ b ∈ Icc 1 B, phase ((b:ℝ)*(((i:ℝ)-k)*θ)) := by
    rw [Complex.ofReal_sum]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, col, map_sum,
      sum_mul_sum, map_mul, Complex.conj_ofReal]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sub_mul, mul_sub, phase_sub]
    ring
  have hm := norm_sum_le (s := s) (fun i => ∑ k ∈ s, (α i:ℂ) * α k *
      ∑ b ∈ Icc 1 B, phase ((b:ℝ)*(((i:ℝ)-k)*θ)))
  rw [← he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hm
  apply hm.trans
  refine sum_le_sum fun i _ => ?_
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,gram,le_refl]


private lemma schur {Z : ℝ} (hZ : 0 ≤ Z) (hs : s ⊆ Icc 1 A)
    (hw : ShiftWeight A P α)
    (hg : ∀ i ∈ s, ∑ k ∈ s, gram B (((i:ℝ)-k)*θ) ≤ Z) :
    ∑ i ∈ s, ∑ k ∈ s, |α i| * |α k| * gram B (((i:ℝ)-k)*θ) ≤ P*A*Z := by
  let G (i k : ℕ) := gram B (((i:ℝ)-k)*θ)
  have h1 : ∑ i ∈ s, ∑ k ∈ s, (α i)^2 * G i k ≤ P*A*Z := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (hw.squares hs) hZ)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hg i hi) (sq_nonneg _)
  have h2 : ∑ i ∈ s, ∑ k ∈ s, (α k)^2 * G i k ≤ P*A*Z := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h1
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    simp only [G,← neg_sub (i:ℝ) (k:ℝ),neg_mul,gram_neg]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [two_mul (P*A*Z)]
  refine le_trans ?_ (add_le_add h1 h2)
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  rw [← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (gram_nonneg _ _)
  nlinarith only [sq_nonneg (|α i|-|α k|),sq_abs (α i),sq_abs (α k)]

theorem wKernel_alternative (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hA : 2*D^2 ≤ A) (hB : 12*(D^2)^3 ≤ B)
    (ha : ShiftWeight A P α) (hb : ShiftWeight B P β)
    (hs : s ⊆ Icc 1 A) (θ : ℝ) :
    ‖wKernel α β s B θ‖ ≤ 3*P*A*B/D ∨
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 2*D^2 ∧
      ∃ p : ℤ, |(q:ℝ)*θ-p| ≤ 24*(D^2)^3/((A:ℝ)*B) := by
  rcases gram_alternative (one_le_pow₀ hD) hA hB hs θ with hg|hg
  · left
    have hp := zero_lt_one.trans_le hP
    have hd := zero_lt_one.trans_le hD
    apply le_of_sq_le_sq _ (by positivity)
    apply (kernel_cs hb α s θ).trans
    apply (mul_le_mul_of_nonneg_left ((col_sq α s B θ).trans
      (schur (by positivity) hs ha hg)) (show 0 ≤ P*B by positivity)).trans
    field_simp
    gcongr; norm_num
  · exact Or.inr hg

#print axioms wKernel_alternative


def rowSize (α β : ℕ → ℝ) (s : Finset ℕ) (B u : ℕ) : ℝ :=
  (u:ℝ)⁻¹ * ((∑ i ∈ s, |α i|)*(∑ j ∈ Icc 1 B, |β j|))

theorem rowSize_nonneg (α β : ℕ → ℝ) (s : Finset ℕ) (B u : ℕ) :
    0 ≤ rowSize α β s B u := by
  unfold rowSize
  positivity

theorem rectangle_norm {s : Finset ℕ} {u : ℕ} {z : ℕ → ℕ → ℂ} {E : ℝ}
    (α β : ℕ → ℝ) (B : ℕ) (hz : ∀ a b, ‖z a b‖ ≤ E) :
    ‖(u:ℂ)⁻¹ * ∑ a ∈ s, ∑ b ∈ Icc 1 B, (α a:ℂ) * β b * z a b‖ ≤
      rowSize α β s B u * E := by
  rw [norm_mul,norm_inv,Complex.norm_natCast,rowSize,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul_sum]
  simp only [sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hz i j) (by positivity)

theorem norm_wKernel_le (α β : ℕ → ℝ) (s : Finset ℕ) (B u : ℕ) (θ : ℝ) :
    ‖(u:ℂ)⁻¹ * wKernel α β s B θ‖ ≤ rowSize α β s B u := by
  simpa only [wKernel,mul_one] using rectangle_norm (s := s) (u := u)
    (z := fun a b => phase ((b:ℝ)*(a*θ))) α β B (E := 1) (fun _ _ => (norm_phase _).le)

#print axioms norm_wKernel_le

#print axioms ShiftWeight.total

end Erdos470.Elementary
end
