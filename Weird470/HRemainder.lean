module

public import Weird470.HRoughMass

/-!
# Uniform remainder estimate for the harmonic Selberg identity

Handle the inner log-squared sum below the sieve scale by harmonic mass.
Above that scale use Brun weights and partial summation.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace Erdos470.Elementary

variable {X q R z : ℕ} {a b δ h t u ε K C B D x y A : ℝ} {ξ : ℕ → ℂ}
  {c v : ℕ → ℝ}

theorem harmonic_sieve_error (hc : HarmonicUpper X z h B R c)
    (hv : HarmonicError X z D R c v) (hξ : Twist q ξ) (x y u : ℝ) :
    ‖harmonic X z x y ξ u - sieveSum ((X:ℝ)^x) ((X:ℝ)^y) R c ξ u‖ ≤
      ∑ n ∈ block ((X:ℝ)^x) ((X:ℝ)^y), divisorSum R v n / n := by
  rw [norm_sub_rev,harmonic_signal,band_eq_block,sieveSum,← sum_sub_distrib]
  apply norm_sum_le_of_le
  intro n _
  rw [siftTwist,mul_assoc (rho z n:ℂ),← sub_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hc.upper n)),
    norm_mul,norm_signal,div_eq_mul_inv]
  exact mul_le_mul (hv.error n) (mul_le_of_le_one_left (by positivity) (hξ.bound _))
    (by positivity) (hv.nonneg hc n)

theorem rough_sieve_uniform (hq : 0 < q) (C : ℝ) (ht : 0 < t) (he : 0 < ε)
    (hh : 0 < h) (hb : h ≤ b) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ R c v,
      HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ h B R c ∧ HarmonicError X ⌊(X:ℝ)^δ⌋₊ D R c v) :
    ∀ᶠ X : ℕ in atTop, ∀ x y : ℝ, h ≤ x → x ≤ y → y ≤ b →
    ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖harmonic X ⌊(X:ℝ)^δ⌋₊ x y ξ u‖ ≤ D*b+2*ε := by
  filter_upwards [hw,sieve_cancel hh (hh.le.trans hb) hB C hq ht he,
    sieve_mass_eventually hh hD,neg_power_eventually (by positivity : 0 < h/3) he,
    eventually_ge_atTop 2] with X hw hs hm hr hx
  obtain ⟨R,c,v,hc,hv⟩ := hw
  intro x y hhx hxy hyb ξ hξ u hut hu
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have h₁ := rpow_le_rpow_of_exponent_le hx'.le hhx
  have h₂ := rpow_le_rpow_of_exponent_le hx'.le hxy
  have h₃ := rpow_le_rpow_of_exponent_le hx'.le hyb
  have hs' := hs _ _ h₁ h₂ h₃ R hc.level c hc.bound hc.nonneg hc.mass hc.mean ξ hξ u hut hu
  have hm' := hm _ _ h₁ h₂ R hc.level v (hv.nonneg hc) hv.mass hv.mean
  rw [log_rpow hp,log_rpow hp,← sub_mul,mul_div_cancel_right₀ _ (log_pos hx').ne'] at hm'
  have hv' := (harmonic_sieve_error hc hv hξ x y u).trans hm'
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hv' hs').trans ?_)
  have h₄ := mul_le_mul_of_nonneg_left (show y-x ≤ b by linarith) hD
  linarith only [h₄,hr]


theorem weightedRough_split (hx : 1 < (X:ℝ)) (hh : 0 ≤ h) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hm : (∑ n ∈ Icc 1 ⌊(X:ℝ)^h⌋₊, rho z n / n) ≤ K)
    (hξ : Twist q ξ) (hxy : x ≤ y) (hy : y ≤ b)
    (hf : ∀ r s : ℝ, h ≤ r → r ≤ s → s ≤ b → ‖harmonic X z r s ξ u‖ ≤ A) :
    ‖weightedRough X z x y ξ u‖ ≤ h^2*K + 2*b^2*A := by
  have high (r : ℝ) (hr : h ≤ r) (hry : r ≤ y) :
      ‖weightedRough X z r y ξ u‖ ≤ 2*b^2*A :=
    (weightedRough_abel hx hry hA (fun s hs hsy => hf r s hr hs (hsy.trans hy))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ((hh.trans hr).trans hry) hy 2) (by norm_num)) hA)
  rcases le_total y h with h₁ | h₁
  · exact (weightedRough_low hx hh hξ h₁ x u hm).trans (le_add_of_nonneg_right (by positivity))
  rcases le_total h x with h₂ | h₂
  · exact (high x h₂ hxy).trans (le_add_of_nonneg_left (by positivity))
  have he : weightedRough X z x y ξ u = weightedRough X z x h ξ u + weightedRough X z h y ξ u :=
    (band_split _ hx.le h₂ h₁).symm
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add (weightedRough_low hx hh hξ le_rfl x u hm) (high h le_rfl h₁))

theorem norm_moebius_le (d : ℕ) : ‖(μ d : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

theorem roughRHS_bound (hab : a ≤ b) (hξ : Twist q ξ) (hA : 0 ≤ A)
    (hm : (∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, rho z n / n) ≤ K)
    (hf : ∀ x y : ℝ, x ≤ y → y ≤ b → ∀ f : ℕ → ℂ, Twist q f →
      ‖weightedRough X z x y f u‖ ≤ A) :
    ‖roughRHS X z a b ξ u‖ ≤ K * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hA)
  rw [sum_mul]
  apply norm_sum_le_of_le
  intro d _
  rw [norm_mul]
  refine mul_le_mul ?_ (hf _ _ (sub_le_sub hab le_rfl) (sub_le_self _ (logIndex_nonneg X d))
    _ (hξ.scale d)) (norm_nonneg _) (div_nonneg (rho_nonneg z d) (Nat.cast_nonneg _))
  rw [norm_mul,norm_signal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rho_nonneg _ _),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (rho_nonneg z d) (norm_moebius_le d)) (by positivity)


/-- Losses from deleting small prime factors, summing the low range absolutely,
and applying the majorant on the high range, respectively. -/
def selbergCost (K b h δ D ε : ℝ) :=
  (9*b+6)*δ + roughCost K b δ * (h^2*roughCost K h δ + 2*b^2*(D*b+2*ε))

theorem selberg_cost_bound (hq : 0 < q) (C : ℝ) (ht : 0 < t) (he : 0 < ε)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hh : δ ≤ h) (hb : h ≤ b) (hab : a ≤ b)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hm : ∀ r : ℝ, δ ≤ r → ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Icc 1 ⌊(X:ℝ)^r⌋₊, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤ roughCost K r δ)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ R c v,
      HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ h B R c ∧ HarmonicError X ⌊(X:ℝ)^δ⌋₊ D R c v) :
    ∀ᶠ X : ℕ in atTop, ∀ ξ : ℕ → ℂ, Twist q ξ → ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖firstWave X a b ξ u + doubleWave X a b ξ u‖ ≤ selbergCost K b h δ D ε := by
  have h₀ := hd.trans_le hh
  have hb' := h₀.trans_le hb
  have hK' := rough_cost_pos hK h₀.le hd
  filter_upwards [band_control hd,hm h hh,hm b (hh.trans hb),
    rough_sieve_uniform hq C ht he h₀ hb hB hD hw] with X hc h₁ h₂ h₃
  intro ξ hξ u hut hu
  refine (hc.selberg_loss hd.le hd' (hh.trans hb) hξ a u).trans
    (add_le_add le_rfl (roughRHS_bound hab hξ ?_ h₂ ?_))
  · positivity
  intro x y hxy hy f hf
  exact weightedRough_split hc.base h₀.le hK'.le (by positivity) h₁ hf hxy hy
    (fun r s hr hrs hs => h₃ r s hr hrs hs f hf u hut hu)

end Erdos470.Elementary
end
