import HSelberg
import ProdCancel

/-!
# Prime and rough cancellation with arbitrary periodic multipliers

No character decomposition is required. The weighted prime estimate gives
a uniform bound for von Mangoldt sums. Inserting the exact identity
log n = ∑ d ∣ n, Λ(d) and dividing out the logarithm yields the rough result.
-/

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {X q : ℕ} {a b δ x y u K C t ε : ℝ} {ξ : ℕ → ℂ}

/-- (10), uniformly on moving intervals. -/
theorem prime_cancellation (hq : 0 < q) (C : ℝ) (ht : 0 < t) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ b →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖∑ p ∈ band X x y with p.Prime,
        ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p‖ ≤ ε :=
  prime_from_selberg hq ht (hasSelberg hq C ht) hb he

theorem logRough_bound (hc : BandControl X ε) (h : UniformWave q C t 0 b ε X)
    (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hm : (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤ K)
    (hξ : Twist q ξ) (ht : t ≤ |u|) (hu : |u| ≤ (X:ℝ)^C)
    (hxy : x ≤ y) (hy : y ≤ b) :
    ‖logRough X ⌊(X:ℝ)^δ⌋₊ x y ξ u‖ ≤ K*(2*ε) := by
  have hs : Icc 1 ⌊(X:ℝ)^y⌋₊ ⊆ Icc 1 ⌊(X:ℝ)^b⌋₊ :=
    Icc_subset_Icc le_rfl (Nat.floor_mono (rpow_le_rpow_of_exponent_le hc.base.le hy))
  have hm' := (sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => div_nonneg (rho_nonneg ⌊(X:ℝ)^δ⌋₊ n) (Nat.cast_nonneg n))).trans hm
  rw [rough_single_identity hc.base]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm' (by positivity))
  rw [sum_mul]
  apply norm_sum_le_of_le
  intro d _
  rw [norm_mul,norm_mul,norm_signal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rho_nonneg _ _),← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sift_wave_cancel hc h he hd (hξ.scale d) ht hu
    (sub_le_sub hxy le_rfl) ((sub_le_self _ (logIndex_nonneg X d)).trans hy))
    (div_nonneg (rho_nonneg _ _) (Nat.cast_nonneg _))

/-- (12), uniform in the periodic multiplier and the endpoints. -/
theorem rough_cancellation (hq : 0 < q) (C : ℝ) (ht : 0 < t) (hd : 0 < δ)
    (ha : δ ≤ a) (hab : a ≤ b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖harmonic X ⌊(X:ℝ)^δ⌋₊ x y ξ u‖ ≤ ε := by
  obtain ⟨K,hK,hm⟩ := rough_prefix_bound
  have h₀ := hd.trans_le ha
  have hb := h₀.trans_le hab
  have hk := rough_cost_pos (by linarith : 0 ≤ K) hb.le hd
  let r := a*ε/(2*roughCost K b δ)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [band_control hr,wave_slope_zero hq ht (hasSelberg hq C ht) b r hb hr,
    hm _ _ hd (ha.trans hab)] with X hc h hm
  intro x y hx hxy hy ξ hξ u hut hu
  have hx' := h₀.trans_le hx
  have h₁ (s : ℝ) (hs : x ≤ s) (hs' : s ≤ y) :
      ‖logRough X ⌊(X:ℝ)^δ⌋₊ x s ξ u‖ ≤ roughCost K b δ * (2*r) :=
    logRough_bound hc h hr.le hd.le hm hξ hut hu hs (hs'.trans hy)
  refine (harmonic_abel hc.base hx' hxy (by positivity) h₁).trans ?_
  rw [div_le_iff₀ hx']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx he.le)
  unfold r
  field_simp
  exact le_rfl

theorem hasRoughCancellation (hq : 0 < q) (hd : 0 < δ) (ha : δ ≤ a)
    (hab : a ≤ b) (hξ : Twist q ξ) : HasRoughCancellation δ a b ξ := by
  intro t ε ht he
  filter_upwards [rough_cancellation hq 2 ht hd ha hab he] with X h
  intro u hut hu
  exact h a b le_rfl hab le_rfl ξ hξ u hut (by rwa [rpow_two])

theorem hasProdLarge (hq : 0 < q) (hd : 0 < δ) (ha : δ ≤ a)
    (hab : a ≤ b) (hξ : Twist q ξ) : HasProdLarge δ a b ξ :=
  hasProdLarge_of_cancellation hd ha hab hξ.bound (hasRoughCancellation hq hd ha hab hξ)

theorem Transfer.periodicRoughCancellation : Transfer.PeriodicRoughCancellation := by
  intro q δ a b ξ hq hd ha hab _ hξ
  exact hasRoughCancellation hq hd ha hab.le hξ

#print axioms prime_cancellation
#print axioms rough_cancellation
#print axioms hasProdLarge
#print axioms Transfer.periodicRoughCancellation
end Erdos470.Elementary
end
