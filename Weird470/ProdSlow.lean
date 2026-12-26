module

public import Weird470.ProdSegments

/-!
# Growth bookkeeping for sampled sums

All losses that need to be absorbed are bounded by every fixed positive
power of X. The following closure lemmas let us keep those losses explicit.
-/

@[expose] public section

open Real Filter
noncomputable section
namespace Erdos470.Elementary

def ProdSlow (f : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ X : ℕ in atTop, |f X| ≤ (X:ℝ)^r

theorem prod_nat_rpow_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℕ => (X:ℝ)^r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop

theorem prod_nat_log_atTop :
    Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem prod_scale_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun X : ℕ => gridScale X δ) atTop atTop :=
  prod_nat_log_atTop.const_mul_atTop (by positivity)

namespace ProdSlow

variable {f g : ℕ → ℝ}

theorem bound (hf : ProdSlow f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℕ in atTop, f X ≤ (X:ℝ)^r :=
  (hf r hr).mono fun _ h => (le_abs_self _).trans h

theorem mono (hf : ProdSlow f) (hg : ∀ᶠ X : ℕ in atTop, |g X| ≤ |f X|) : ProdSlow g := by
  intro r hr
  filter_upwards [hf r hr, hg] with X h₁ h₂
  exact h₂.trans h₁

theorem const (C : ℝ) : ProdSlow (fun _ => C) := fun _ hr =>
  (prod_nat_rpow_atTop hr).eventually (eventually_ge_atTop _)

theorem logarithm : ProdSlow (fun X => log (X:ℝ)) := by
  intro r hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_rpow_atTop hr).eventuallyLE] with X h
  simpa only [norm_eq_abs, abs_of_nonneg (show 0 ≤ (X:ℝ)^r by positivity)] using h

theorem mul (hf : ProdSlow f) (hg : ProdSlow g) : ProdSlow (fun X => f X * g X) := by
  intro r hr
  filter_upwards [hf _ (half_pos hr), hg _ (half_pos hr), eventually_ge_atTop 1]
    with X h₁ h₂ hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  rw [abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq
    (by rw [← Real.rpow_add hx, add_halves])

theorem add (hf : ProdSlow f) (hg : ProdSlow g) : ProdSlow (fun X => f X + g X) := by
  intro r hr
  filter_upwards [hf _ (half_pos hr), hg _ (half_pos hr),
    (prod_nat_rpow_atTop (half_pos hr)).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with X h₁ h₂ h₃ hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  calc
    _ ≤ |f X| + |g X| := abs_add_le _ _
    _ ≤ 2 * (X:ℝ)^(r/2) := by linarith
    _ ≤ (X:ℝ)^(r/2) * (X:ℝ)^(r/2) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, add_halves]

theorem pow (hf : ProdSlow f) (m : ℕ) : ProdSlow (fun X => (f X)^m) := by
  induction m with
  | zero => simpa only [pow_zero] using const 1
  | succ m ih => simp_rw [pow_succ]; exact ih.mul hf

theorem neg_power_bound (hf : ProdSlow f) {κ ε : ℝ} (hκ : 0 < κ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, f X * (X:ℝ)^(-κ) ≤ ε := by
  have h : Tendsto (fun X : ℕ => (X:ℝ)^(-(κ/2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (half_pos hκ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hf.bound (half_pos hκ), h.eventually_le_const he, eventually_ge_atTop 1]
    with X h₁ h₂ hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
    (by rw [← Real.rpow_add hx, show κ/2 + -κ = -(κ/2) by ring]; exact h₂)

theorem scale (δ : ℝ) : ProdSlow (fun X => gridScale X δ) :=
  (const _).mul logarithm

theorem grid_card_eventually_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ((prodGrid X δ).card:ℝ) ≤ X := by
  filter_upwards [((scale δ).add (const 1)).bound (show (0:ℝ) < 0.66 by norm_num),
    (prod_scale_atTop hδ).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with X h₁ h₂ hX
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx' : 0 < (X:ℝ) := by linarith
  have hQ : 0 < gridScale X δ := by linarith
  calc
    _ ≤ gridScale X δ * (X:ℝ)^(0.34:ℝ) + 1 := prodGrid_size hQ
    _ ≤ (gridScale X δ + 1) * (X:ℝ)^(0.34:ℝ) := by
      linarith [Real.one_le_rpow hx (show (0:ℝ) ≤ 0.34 by norm_num)]
    _ ≤ (X:ℝ)^(0.66:ℝ) * (X:ℝ)^(0.34:ℝ) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [← Real.rpow_add hx']; norm_num

theorem grid_log {δ : ℝ} (hδ : 0 < δ) :
    ProdSlow (fun X => log ((prodGrid X δ).card:ℝ)) := by
  apply logarithm.mono
  filter_upwards [grid_card_eventually_le hδ] with X hX
  have hg : 1 ≤ ((prodGrid X δ).card:ℝ) := by exact_mod_cast prodGrid_pos X δ
  rw [abs_of_nonneg (Real.log_nonneg hg)]
  exact (Real.log_le_log (by linarith) hX).trans (le_abs_self _)

theorem row {δ : ℝ} (hδ : 0 < δ) : ProdSlow (fun X => prodRow X δ) :=
  (const 1).add (((const 2).mul (scale δ)).mul ((const 1).add (grid_log hδ)))

theorem cost (c M C : ℝ) : ProdSlow (fun X => prodCost X c M C) :=
  ((const (M^2)).mul ((const 1).add ((const c).mul logarithm))).mul (const C)

theorem levelCost {δ : ℝ} (hδ : 0 < δ) (c M C : ℝ) :
    ProdSlow (fun X => prodLevelCost X δ c M C) :=
  (((const 2).mul (cost c M C)).mul (logarithm.mul (row hδ))).mul
    ((const 1).add ((const 8).mul ((cost c M C).pow 2)))

end ProdSlow
end Erdos470.Elementary
end
