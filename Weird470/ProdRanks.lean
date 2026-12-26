module

public import Weird470.ProdDefs
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A finite interpolation lemma

The rank of a value includes ties. Its reciprocal has a harmonic sum. This
gives a direct alternative to subdividing every individual factor into levels.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Erdos470.Elementary

variable {ι : Type} {k : ℕ}

def levelCount (S : Finset ι) (f : ι → ℝ) (j : ι) : ℕ :=
  (S.filter fun l => f j ≤ f l).card

theorem levelCount_pos (S : Finset ι) (f : ι → ℝ) {j : ι} (hj : j ∈ S) :
    0 < levelCount S f j :=
  Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, le_rfl⟩⟩

theorem levelCount_ge_one (S : Finset ι) (f : ι → ℝ) {j : ι} (hj : j ∈ S) :
    1 ≤ (levelCount S f j : ℝ) :=
  by exact_mod_cast (Nat.succ_le_iff.mpr (levelCount_pos S f hj))

private theorem sum_inv_levelCount_aux (S : Finset ι) (f : ι → ℝ) (T : Finset ι)
    (hT : T ⊆ S) : (∑ j ∈ T, (levelCount S f j : ℝ)⁻¹) ≤ ↑(_root_.harmonic T.card) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T.Nonempty
    · obtain ⟨x, hx, hmin⟩ := T.exists_min_image f he
      have hcard : T.card ≤ levelCount S f x :=
        card_le_card fun j hj => mem_filter.mpr ⟨hT hj, hmin j hj⟩
      have ht : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr he
      have h₁ := ih (T.erase x) (erase_ssubset hx) ((erase_subset x T).trans hT)
      have h₂ : (levelCount S f x : ℝ)⁻¹ ≤ (T.card:ℝ)⁻¹ :=
        inv_anti₀ ht (by exact_mod_cast hcard)
      rw [← sum_erase_add T _ hx]
      refine (add_le_add h₁ h₂).trans_eq ?_
      rw [← card_erase_add_one hx, harmonic_succ]
      push_cast
      rfl
    · simp [not_nonempty_iff_eq_empty.mp he]

theorem sum_inv_levelCount (S : Finset ι) (f : ι → ℝ) :
    (∑ j ∈ S, (levelCount S f j : ℝ)⁻¹) ≤ 1 + log (S.card:ℝ) :=
  (sum_inv_levelCount_aux S f S (Subset.refl _)).trans (harmonic_le_one_add_log _)

private theorem interpolate_rank {r P U M A : ℝ} (hr : 1 ≤ r) (hP : 0 ≤ P)
    (hU : P ≤ U) (hM : 1 ≤ M) (hA : 0.998 ≤ A) (hle : r ^ ((1.01:ℝ)*A) * P ≤ M) :
    r * P ≤ M * U ^ (0.001:ℝ) := by
  have hr₀ : 0 ≤ r := by linarith
  have hM₀ : 0 ≤ M := by linarith
  have h₁ : r ≤ (r ^ ((1.01:ℝ)*A)) ^ (0.999:ℝ) := by
    rw [← Real.rpow_mul hr₀]
    exact (Real.rpow_one r).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
  have h₂ : P = P ^ (0.999:ℝ) * P ^ (0.001:ℝ) := by
    rw [← Real.rpow_add' hP (by norm_num)]
    norm_num
  calc
    r * P = r * (P ^ (0.999:ℝ) * P ^ (0.001:ℝ)) := congrArg (r * ·) h₂
    _ ≤ (r ^ ((1.01:ℝ)*A)) ^ (0.999:ℝ) * (P ^ (0.999:ℝ) * P ^ (0.001:ℝ)) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (r ^ ((1.01:ℝ)*A) * P) ^ (0.999:ℝ) * P ^ (0.001:ℝ) := by
      rw [Real.mul_rpow (by positivity) hP, mul_assoc]
    _ ≤ M ^ (0.999:ℝ) * U ^ (0.001:ℝ) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hle (by norm_num))
        (Real.rpow_le_rpow hP hU (by norm_num)) (by positivity) (by positivity)
    _ ≤ M * U ^ (0.001:ℝ) := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hM (show (0.999:ℝ) ≤ 1 by norm_num)).trans_eq
        (Real.rpow_one M)) (Real.rpow_nonneg (hP.trans hU) _)

/-- Interpolate a common product bound with separate rank bounds.
The exponent sum gives a margin above one after multiplication by 1.01. -/
theorem sum_prod_of_levelCount {S T : Finset ι} (hT : T ⊆ S) (hk : 0 < k)
    (f : Fin k → ι → ℝ) (a : Fin k → ℝ) {M U : ℝ} (hM : 1 ≤ M) (hU : 0 ≤ U)
    (hf : ∀ i j, 0 ≤ f i j) (ha : ∀ i, 0 ≤ a i) (hA : 0.998 ≤ ∑ i, a i)
    (hweak : ∀ i j, j ∈ S → (levelCount S (f i) j : ℝ) ^ ((1.01:ℝ) * a i) * f i j ≤ M)
    (hsmall : ∀ j ∈ T, (∏ i, f i j) ≤ U) :
    (∑ j ∈ T, ∏ i, f i j) ≤ M ^ k * U ^ (0.001:ℝ) * ((k:ℝ) * (1 + log (S.card:ℝ))) := by
  have hM₀ : 0 ≤ M := by linarith
  have hpt (j : ι) (hj : j ∈ T) :
      (∏ i, f i j) ≤ (M ^ k * U ^ (0.001:ℝ)) *
        ∑ i, (levelCount S (f i) j : ℝ)⁻¹ := by
    obtain ⟨i₀, hi₀, hmin⟩ := univ.exists_min_image (fun i => (levelCount S (f i) j : ℝ))
      ⟨⟨0,hk⟩, mem_univ _⟩
    let r : ℝ := levelCount S (f i₀) j
    have hr : 1 ≤ r := levelCount_ge_one S (f i₀) (hT hj)
    have hr₀ : 0 < r := by linarith
    have hprod : r ^ ((1.01:ℝ) * ∑ i, a i) * ∏ i, f i j ≤ M ^ k := by
      rw [Finset.mul_sum, Real.rpow_sum_of_pos hr₀, ← prod_mul_distrib]
      calc
        _ ≤ ∏ _ : Fin k, M := by
          apply prod_le_prod₀
          · exact fun i _ => mul_nonneg (Real.rpow_nonneg hr₀.le _) (hf i j)
          intro i hi
          exact (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hr₀.le (hmin i hi)
                (mul_nonneg (by norm_num) (ha i))) (hf i j)).trans (hweak i j (hT hj))
        _ = _ := by simp
    have hi := interpolate_rank hr (prod_nonneg fun i _ => hf i j) (hsmall j hj)
      (one_le_pow₀ hM (n := k)) hA hprod
    calc
      _ ≤ (M ^ k * U ^ (0.001:ℝ)) * r⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hr₀, mul_comm]
        exact hi
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun i => (levelCount S (f i) j : ℝ)⁻¹)
          (fun i _ => by positivity) hi₀) (by positivity)
  calc
    _ ≤ ∑ j ∈ T, (M ^ k * U ^ (0.001:ℝ)) * ∑ i, (levelCount S (f i) j : ℝ)⁻¹ :=
      sum_le_sum hpt
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _ : Fin k, (1 + log (S.card:ℝ)) := by
          apply sum_le_sum
          intro i _
          exact (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans
            (sum_inv_levelCount S (f i))
        _ = _ := by simp [mul_add]

end Erdos470.Elementary
end
