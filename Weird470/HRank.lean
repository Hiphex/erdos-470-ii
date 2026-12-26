module

public import Weird470.HSieve
public import Mathlib.Analysis.PSeries

/-!
# From level counts to cubic moments

Deleting a point of minimum size at each step avoids discretizing the
possible levels. The remaining cardinality bounds that minimum.
-/

@[expose] public section

open Filter Finset Real
noncomputable section
namespace Erdos470.Elementary

private theorem cube_level {r₀ U r D : ℝ} (h₀ : 0 ≤ r₀) (hU : r₀ ≤ U)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (h : r₀^2 * r ≤ D * (1 + log r)) :
    r₀^3 ≤ (11*D)^(1.25:ℝ) * √U * r^(-1.125:ℝ) := by
  have hr' : 0 < r := by linarith
  have h₁ : 1 + log r ≤ 11 * r^(0.1:ℝ) := by
    linarith [(le_div_iff₀ (by norm_num : (0:ℝ) < 0.1)).mp
      (log_le_rpow_div hr'.le (show (0:ℝ) < 0.1 by norm_num)),
      one_le_rpow hr (show (0:ℝ) ≤ 0.1 by norm_num)]
  have h₂ : r₀^2 ≤ (11*D)*r^(-0.9:ℝ) := by
    rw [show (-0.9:ℝ) = 0.1-1 by norm_num,rpow_sub hr',rpow_one,← mul_div_assoc,
      le_div_iff₀ hr']
    exact h.trans ((mul_le_mul_of_nonneg_left h₁ hD).trans_eq (by ring))
  have h₃ := mul_le_mul (rpow_le_rpow (sq_nonneg _) h₂ (show (0:ℝ) ≤ 1.25 by norm_num))
    (sqrt_le_sqrt hU) (sqrt_nonneg _) (by positivity)
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hr'.le,
    show (-0.9:ℝ) * 1.25 = -1.125 by norm_num] at h₃
  have he : (r₀^2)^(1.25:ℝ)*√r₀ = r₀^3 := by
    rw [← rpow_natCast,← rpow_mul h₀,sqrt_eq_rpow,← rpow_add' h₀ (by norm_num)]
    norm_num
  rw [he] at h₃
  exact h₃.trans_eq (by ring)

variable {ι : Type} {D U : ℝ} {f : ι → ℝ}

private theorem cube_finite (S : Finset ι) (hD : 0 ≤ D)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ U)
    (h : ∀ T ⊆ S, ∀ i ∈ T, (∀ j ∈ T, f i ≤ f j) →
      f i ^ 2 * T.card ≤ D * (1 + log (T.card:ℝ))) :
    (∑ i ∈ S, f i ^ 3) ≤
      ∑ k ∈ Icc 1 S.card, (11*D)^(1.25:ℝ) * √U * (k:ℝ)^(-1.125:ℝ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i,hi,hi'⟩ := S.exists_min_image f hs
    have h₁ := ih (S.erase i) (erase_ssubset hi)
      (fun j hj => hf _ (mem_of_mem_erase hj))
      (fun T ht => h T (ht.trans (erase_subset _ _)))
    have h₂ := cube_level (hf _ hi).1 (hf _ hi).2
      (show 1 ≤ (S.card:ℝ) by exact_mod_cast card_pos.mpr hs) hD (h S (Subset.refl S) i hi hi')
    rw [← sum_erase_add S _ hi]
    have he := sum_Icc_succ_top (show 1 ≤ (S.erase i).card + 1 by omega)
      (fun k : ℕ => (11*D)^(1.25:ℝ) * √U * (k:ℝ)^(-1.125:ℝ))
    rw [card_erase_add_one hi] at he
    rw [he]
    exact add_le_add h₁ h₂


theorem cube_moment (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ι) (f : ι → ℝ) (U : ℝ),
      (∀ i ∈ S, 0 ≤ f i ∧ f i ≤ U) →
      (∀ T ⊆ S, ∀ i ∈ T, (∀ j ∈ T, f i ≤ f j) →
        f i ^ 2 * T.card ≤ D * (1 + log (T.card:ℝ))) →
      (∑ i ∈ S, f i ^ 3) ≤ C * √U := by
  have hs := Real.summable_nat_rpow.mpr (by norm_num : (-1.125:ℝ) < -1)
  have hp := hs.tsum_pos (fun i => by positivity) 1 (by norm_num)
  let C := (11*D)^(1.25:ℝ) * ∑' k : ℕ, (k:ℝ)^(-1.125:ℝ)
  refine ⟨C, by unfold C; positivity,?_⟩
  intro S f U hf h
  refine (cube_finite S hD.le hf h).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => by positivity))
    (by positivity)).trans_eq (by unfold C; ring)

end Erdos470.Elementary
end
