import HDouble

/-!
# Iterating the Selberg contraction
-/

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

/-- Normalized harmonic Selberg identity (11), in the moving-frequency range. -/
def HasSelberg (q : ℕ) (C t : ℝ) : Prop :=
  ∀ a b ε : ℝ, 0 < a → a < b → 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖firstWave X a b ξ u + doubleWave X a b ξ u‖ ≤ ε

variable {q X : ℕ} {C t D a b η ε : ℝ}

private theorem contract_cost (_ha : 0 < a) (hab : a < b) (hD : D^2 ≤ 1)
    (h : b-a ≤ η/2*a) {r : ℝ} (hr : (b-a+2)*r = a*ε) :
    (b-a)*(b-a+r)+(r+(D^2*b*(b-a)+r)) ≤ a*((D^2+η)*(b-a)+ε) := by
  have h₁ := mul_le_mul_of_nonneg_right hD (sq_nonneg (b-a))
  have h₂ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab.le)
  linarith only [h₁,h₂,hr]

theorem Slope.square (hs : HasSelberg q C t) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (h : Slope q C t D) : Slope q C t (D^2) := by
  have hD := pow_le_one₀ hd hd' (n := 2)
  refine slope_of_narrow (sq_nonneg D) hD ?_
  intro η hη
  refine ⟨η/2,half_pos hη,?_⟩
  intro a b ha hab hwidth ε he
  let r := a*ε/(b-a+2)
  have hr : 0 < r := div_pos (by positivity) (by linarith)
  have hr' : (b-a+2)*r = a*ε := mul_div_cancel₀ _ (by linarith)
  filter_upwards [band_control hr,h.double_bound hd hd' hab.le (ha.trans hab) hr,
    hs a b r ha hab hr] with X hc hh hs
  intro ξ hξ u ht hu
  have h₁ := first_wave_approx hc hξ hab.le u
  have h₂ := hh ξ hξ u ht hu
  have h₃ := hs ξ hξ u ht hu
  have h₄ := (norm_sub_le _ _).trans (add_le_add h₃ h₂)
  rw [add_sub_cancel_right] at h₄
  have h₅ := (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₄)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at h₅
  exact (mul_le_mul_iff_right₀ ha).mp (h₅.trans (contract_cost ha hab hD hwidth hr'))

theorem Slope.iterate (hs : HasSelberg q C t) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (h : Slope q C t D) (n : ℕ) : Slope q C t (D^(2^n)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul]
    exact ih.square hs (by positivity) (pow_le_one₀ hd hd')

theorem wave_slope_zero (hq : 0 < q) (ht : 0 < t) (hs : HasSelberg q C t) :
    Slope q C t 0 := by
  obtain ⟨D,hd,hd',h⟩ := slope_strict hq C ht
  refine slope_of_fixed le_rfl zero_le_one ?_
  intro a b ha hab ε he
  have ht₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  obtain ⟨n,hn⟩ := (ht₀.eventually_le_const (div_pos (half_pos he) (sub_pos.mpr hab))).exists
  have hn' : D^(2^n) * (b-a) ≤ ε/2 := (le_div_iff₀ (sub_pos.mpr hab)).mp hn
  filter_upwards [h.iterate hs hd hd'.le n b _ (ha.trans hab) (half_pos he)] with X hX
  intro ξ hξ u ht hu
  exact (hX _ _ hab.le le_rfl ξ hξ u ht hu).trans (by linarith)


theorem prime_from_selberg (hq : 0 < q) (ht : 0 < t) (hs : HasSelberg q C t)
    {B : ℝ} (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ B →
      ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖∑ p ∈ band X a b with p.Prime,
        ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p‖ ≤ ε := by
  filter_upwards [wave_slope_zero hq ht hs B _ hb (half_pos he),
    band_control (half_pos he)] with X h hc
  intro a b ha hab hB ξ hξ u ht hu
  have h₁ := h a b hab hB ξ hξ u ht hu
  have h₂ := wave_prime hc hξ ha hab u
  rw [norm_sub_rev] at h₂
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))

#print axioms wave_slope_zero
#print axioms prime_from_selberg
end Erdos470.Elementary
end
