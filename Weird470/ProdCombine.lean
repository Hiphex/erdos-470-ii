module

public import Weird470.ProdWeak

/-!
# Combining the large and small values

The elementary bound by a sum of cubes suffices on the common large-value
set. Its complement has a small product at each point, so the rank estimate
controls the sum there.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Erdos470.Elementary

variable {k : ℕ} {S E : Finset ℤ} {f : Fin k → ℤ → ℝ} {B U τ : ℝ}

private theorem prod_le_cube_sum (hk : 3 ≤ k) (hB : 1 ≤ B)
    (hf : ∀ i j, 0 ≤ f i j) {j : ℤ} (h : ∀ i, f i j ≤ B) :
    (∏ i, f i j) ≤ B^k * ∑ i, f i j ^ 3 := by
  have hk' : 0 < k := by omega
  have hB' : 0 ≤ B := by linarith
  obtain ⟨i, hi, hmax⟩ := univ.exists_max_image (fun i => f i j)
    ⟨⟨0,hk'⟩, mem_univ _⟩
  have h₃ : 0 ≤ f i j ^ 3 := pow_nonneg (hf i j) _
  calc
    _ ≤ ∏ _ : Fin k, f i j := prod_le_prod₀ (fun l _ => hf l j) hmax
    _ = (f i j)^(k-3) * f i j^3 := by rw [← pow_add, Nat.sub_add_cancel hk]; simp
    _ ≤ _ := mul_le_mul
      ((pow_le_pow_left₀ (hf i j) (h i) _).trans (pow_le_pow_right₀ hB (Nat.sub_le _ _)))
      (single_le_sum (f:=fun l => f l j ^ 3) (fun l _ => pow_nonneg (hf l j) _) hi)
      h₃ (by positivity)

private theorem prod_le_small (hB : 1 ≤ B) (hf : ∀ i j, 0 ≤ f i j)
    {j : ℤ} (h : ∀ i, f i j ≤ B) (hsmall : ¬∀ i, τ ≤ f i j) :
    (∏ i, f i j) ≤ B^k * τ := by
  have hB' : 0 ≤ B := by linarith
  obtain ⟨i, hi⟩ := not_forall.mp hsmall
  have h₁ : (∏ l ∈ univ.erase i, f l j) ≤ B^k := by
    calc
      _ ≤ ∏ _ ∈ univ.erase i, B := prod_le_prod₀ (fun l _ => hf l j) (fun l _ => h l)
      _ ≤ _ := by
        rw [prod_const]
        exact pow_le_pow_right₀ hB (by simp)
  rw [← prod_erase_mul _ _ (mem_univ i)]
  exact mul_le_mul h₁ (not_le.mp hi).le (hf i j) (by positivity)

private theorem prod_large_bound (hk : 3 ≤ k) (hB : 1 ≤ B) (hf : ∀ i j, 0 ≤ f i j)
    (h : ∀ i j, j ∈ E → f i j ≤ B)
    (hl : ∀ i, (∑ j ∈ E with τ ≤ f i j, f i j ^ 3) ≤ U) :
    (∑ j ∈ E with ∀ i, τ ≤ f i j, ∏ i, f i j) ≤ B^k * (k*U) := by
  have hB' : 0 ≤ B := by linarith
  let T := E.filter fun j => ∀ i, τ ≤ f i j
  calc
    _ ≤ ∑ j ∈ T, B^k * ∑ i, f i j ^ 3 :=
      sum_le_sum fun j hj => prod_le_cube_sum hk hB hf (fun i => h i j (mem_filter.mp hj).1)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _ : Fin k, U := by
          apply sum_le_sum
          intro i _
          apply le_trans _ (hl i)
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => pow_nonneg (hf i j) _)
          intro j hj
          exact mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2 i⟩
        _ = _ := by simp

private theorem prod_point_bound {g : ℤ → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hB : 1 ≤ B) (hτ : τ ≤ 1)
    (h : (∑ j ∈ S with τ ≤ g j, g j ^ 3) ≤ B) {j : ℤ} (hj : j ∈ S) :
    g j ≤ B := by
  by_cases h₁ : g j ≤ 1
  · exact h₁.trans hB
  have hp := (not_le.mp h₁).le
  have hj' : j ∈ S.filter (fun j => τ ≤ g j) := mem_filter.mpr ⟨hj, hτ.trans hp⟩
  exact (le_self_pow₀ hp (by decide : (3:ℕ) ≠ 0)).trans
    ((single_le_sum (f:=fun j => g j^3) (fun _ _ => pow_nonneg (hg _) _) hj').trans h)

theorem prod_combined_bound {a : Fin k → ℝ} {M : ℝ} (hk : 3 ≤ k) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hf : ∀ i j, 0 ≤ f i j)
    (ha : ∀ i, 0 ≤ a i) (hA : 0.998 ≤ ∑ i, a i)
    (hweak : ∀ i j, j ∈ S → (levelCount S (f i) j : ℝ) ^ ((1.01:ℝ) * a i) * f i j ≤ M)
    (hbig : ∀ i, (∑ j ∈ S with τ ≤ f i j, f i j ^ 3) ≤ B)
    (hE : E ⊆ S) (hl : ∀ i, (∑ j ∈ E with τ ≤ f i j, f i j ^ 3) ≤ U) :
    (∑ j ∈ E, ∏ i, f i j) ≤
      B^k * (k*U) + M^k * (B^k * τ) ^ (0.001:ℝ) * (k * (1 + log (S.card:ℝ))) := by
  have hB' : 0 ≤ B := by linarith
  have h i j (hj : j ∈ E) := prod_point_bound (hf i) hB hτ' (hbig i) (hE hj)
  rw [← sum_filter_add_sum_filter_not E (fun j => ∀ i, τ ≤ f i j)]
  apply add_le_add (prod_large_bound hk hB hf h hl)
  apply sum_prod_of_levelCount ((filter_subset _ _).trans hE) (by omega) f a hM
    (by positivity) hf ha hA hweak
  intro j hj
  obtain ⟨hj,hsmall⟩ := mem_filter.mp hj
  exact prod_le_small hB hf (fun i => h i j hj) hsmall

end Erdos470.Elementary
end
