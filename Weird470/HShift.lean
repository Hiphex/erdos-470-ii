module

public import Weird470.ProdGram
public import Weird470.HDeriv

/-!
# Shift averaging

The translates of the input form the columns of a finite matrix.
Its Gram matrix records the correlations over all nonnegative shifts.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {a b k l K : ℕ}

private def shifted (a b : ℕ) (z : ℕ → ℂ) (k i : ℕ) : ℂ :=
  if i ∈ Ico (a+k) (b+k) then z (i-k) else 0

private theorem shifted_sum (a b : ℕ) (z : ℕ → ℂ) (hk : k < K) :
    (∑ i ∈ Ico a (b+K), shifted a b z k i) = ∑ i ∈ Ico a b, z i := by
  have hsub : Ico (a+k) (b+k) ⊆ Ico a (b+K) :=
    fun _ hi => mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  rw [← sum_subset (f := shifted a b z k) hsub (fun i _ hi => ite_eq_right hi), ← sum_Ico_add']
  apply sum_congr rfl
  intro i hi
  have h : i+k ∈ Ico (a+k) (b+k) := mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  simp [shifted,h]

private theorem shifted_corr (a b : ℕ) (z : ℕ → ℂ) (hkl : k ≤ l) (hl : l < K) :
    (∑ i ∈ Ico a (b+K), shifted a b z k i * conj (shifted a b z l i)) =
      ∑ i ∈ Ico a (b-(l-k)), z (i+(l-k)) * conj (z i) := by
  have hsub : Ico (a+l) (b-(l-k)+l) ⊆ Ico a (b+K) :=
    fun _ hi => mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  have hzero (i : ℕ) (_ : i ∈ Ico a (b+K)) (hi : i ∉ Ico (a+l) (b-(l-k)+l)) :
      shifted a b z k i * conj (shifted a b z l i) = 0 := by
    by_cases h : i ∈ Ico (a+k) (b+k)
    · have h' : i ∉ Ico (a+l) (b+l) := by simp only [mem_Ico] at *; omega
      simp only [shifted, ite_eq_right h', map_zero, mul_zero]
    · simp only [shifted, ite_eq_right h, zero_mul]
  rw [← sum_subset hsub hzero, ← sum_Ico_add']
  apply sum_congr rfl
  intro i hi
  have hk : i+l ∈ Ico (a+k) (b+k) := mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  have hl' : i+l ∈ Ico (a+l) (b+l) := mem_Ico.mpr (by obtain ⟨_,_⟩ := mem_Ico.mp hi; omega)
  simp only [shifted, ite_eq_left hk, ite_eq_left hl', Nat.add_sub_cancel,
    show i+l-k = i+(l-k) by omega]

private theorem row_le (A : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hs : ∀ i j, A i j = A j i)
    (hf : ∀ i j, i ≤ j → j < K → A i j = g (j-i))
    (hk : k ∈ range K) :
    (∑ l ∈ range K, A k l) ≤ 2 * ∑ h ∈ range K, g h := by
  have hk' := mem_range.mp hk
  rw [← sum_filter_add_sum_filter_not (range K) (fun l => k ≤ l), two_mul]
  apply add_le_add
  · let s := (range K).filter (fun l => k ≤ l)
    let f := fun l => l-k
    have hi : Set.InjOn f s := by
      intro i hi j hj hij
      simp only [s, mem_coe, mem_filter, mem_range, f] at hi hj hij
      omega
    have ht : s.image f ⊆ range K := by
      intro i h
      obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp (mem_filter.mp hl).1))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hg i))
    rw [sum_image hi]
    exact le_of_eq (sum_congr rfl fun i hi =>
      hf _ _ (mem_filter.mp hi).2 (mem_range.mp (mem_filter.mp hi).1))
  · let s := (range K).filter (fun l => ¬ k ≤ l)
    let f := fun l => k-l
    have hi : Set.InjOn f s := by
      intro i hi j hj hij
      simp only [s, mem_coe, mem_filter, mem_range, f] at hi hj hij
      omega
    have ht : s.image f ⊆ range K := by
      intro i h
      obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) hk')
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hg i))
    rw [sum_image hi]
    exact le_of_eq (sum_congr rfl fun i hi =>
      (hs k i).trans (hf _ _ (lt_of_not_ge (mem_filter.mp hi).2).le hk'))


/-- A finite differencing inequality valid even when fewer than K terms are present. -/
theorem shift_gram (a b : ℕ) (z : ℕ → ℂ) (hK : 1 ≤ K) :
    ‖∑ i ∈ Ico a b, z i‖^2 * K ≤ (((Ico a b).card:ℝ) + K) *
      (2 * ∑ h ∈ range K, ‖∑ i ∈ Ico a (b-h), z (i+h) * conj (z i)‖) := by
  let J := Ico a (b+K)
  let A := fun k l => ‖∑ i ∈ J, shifted a b z k i * conj (shifted a b z l i)‖
  let g := fun h => ‖∑ i ∈ Ico a (b-h), z (i+h) * conj (z i)‖
  have hs (k l : ℕ) : A k l = A l k := by
    unfold A
    rw [← Complex.norm_conj (∑ i ∈ J, shifted a b z k i * conj (shifted a b z l i)), map_sum]
    apply congrArg (fun x : ℂ => ‖x‖)
    apply sum_congr rfl
    intro i _
    rw [map_mul, starRingEnd_self_apply, mul_comm]
  have hf (i j : ℕ) (hij : i ≤ j) (hj : j < K) : A i j = g (j-i) := by
    unfold A J g
    rw [shifted_corr a b z hij hj]
  have h₀ := prod_gram_le (range K) J (shifted a b z) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) ‖∑ i ∈ Ico a b, z i‖ (norm_nonneg _) (by simp) (by simp) (by simp)
    (fun i hi => by simp only [one_mul, J, shifted_sum a b z (mem_range.mp hi), le_refl])
  simp only [card_range, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h₀
  have hrow := sum_le_card_nsmul (range K) (fun k => ∑ l ∈ range K, A k l)
    (2 * ∑ h ∈ range K, g h) (fun k hk => row_le A g (fun _ => norm_nonneg _) hs hf hk)
  rw [card_range, nsmul_eq_mul] at hrow
  have hc : (J.card:ℝ) ≤ (Ico a b).card + (K:ℝ) := by
    unfold J
    rw [Nat.card_Ico, Nat.card_Ico]
    exact_mod_cast (by omega : b + K - a ≤ b - a + K)
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_assoc, ← sq]
  exact h₀.trans ((mul_le_mul hc hrow
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq (by ring))


theorem shift_average (a b : ℕ) (z : ℕ → ℂ) (hK : 1 ≤ K)
    (hz : ∀ i ∈ Ico a b, ‖z i‖ ≤ 1) :
    ‖∑ i ∈ Ico a b, z i‖^2 * K ≤ (((Ico a b).card:ℝ) + K) *
      (2 * ((Ico a b).card + ∑ h ∈ Ico 1 K,
        ‖∑ i ∈ Ico a (b-h), z (i+h) * conj (z i)‖)) := by
  refine (shift_gram a b z hK).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity))
  rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive _ (Nat.zero_le 1) hK,
    Nat.Ico_succ_singleton, sum_singleton, Nat.sub_zero]
  simp only [Nat.add_zero]
  refine add_le_add ?_ le_rfl
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul, mul_one] using sum_le_card_nsmul (Ico a b)
    (fun i => ‖z i * conj (z i)‖) 1 (fun i hi => by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hz _ hi)).trans (hz _ hi))

/-- Uniform correlation form for real phases. -/
theorem shift_phase (a b : ℕ) (φ : ℕ → ℝ) (hK : 1 ≤ K)
    {P E : ℝ} (hP : ((Ico a b).card:ℝ) ≤ P) (hK' : (K:ℝ) ≤ P) (hE : 0 ≤ E)
    (hc : ∀ h ∈ Ico 1 K, ‖∑ i ∈ Ico a (b-h), phase (φ (i+h) - φ i)‖ ≤ E) :
    ‖∑ i ∈ Ico a b, phase (φ i)‖^2 ≤ 4*P*(P/K + E) := by
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  have hp' := hp.trans_le hK'
  have h₁ := shift_average a b (fun i => phase (φ i)) hK (by simp)
  simp only [← phase_sub] at h₁
  have h₂ := sum_le_card_nsmul (Ico 1 K)
    (fun h => ‖∑ i ∈ Ico a (b-h), phase (φ (i+h) - φ i)‖) E hc
  rw [nsmul_eq_mul] at h₂
  have h₃ : ((Ico 1 K).card:ℝ) ≤ K := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ hE)
  apply (mul_le_mul_iff_left₀ hp).mp
  exact h₁.trans ((mul_le_mul (add_le_add hP hK')
    (mul_le_mul_of_nonneg_left (add_le_add hP h₄) (by norm_num))
    (by positivity) (by positivity)).trans_eq (by field_simp; ring))

end Erdos470.Elementary
end
