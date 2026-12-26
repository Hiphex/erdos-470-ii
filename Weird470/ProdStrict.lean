module

public import Weird470.ProdUpperPeak
public import Weird470.HMertens

/-!
# A strict bound for a prime logarithmic measure

The loss is uniform over the exponent intervals b ≤ 2a. The same
constant works for all twists bounded by one on the given residue ring.
-/

@[expose] public section

open Finset Filter Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

private theorem peak_strict_arithmetic {K : ℕ} {M L r ε : ℝ}
    (hK : 0 < K) (he : 0 < ε) (hm : M ≤ r + ε/2)
    (h : 2*(K:ℝ)^2 * L ≤ (2*(K:ℝ)^2-1)*M + (r/2 + ε/2)) :
    L ≤ (1 - 1/(4*(K:ℝ)^2))*r + ε := by
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk₀ : 0 < (K:ℝ) := by linarith
  have h₁ : 0 ≤ 2*(K:ℝ)^2 - 1 := by nlinarith
  have h₂ := h.trans (add_le_add (mul_le_mul_of_nonneg_left hm h₁) le_rfl)
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*(K:ℝ)^2 by positivity)).mp
  have hid : 2*(K:ℝ)^2 * (1 - 1/(4*(K:ℝ)^2)) = 2*(K:ℝ)^2 - 1/2 := by
    field_simp
    ring
  rw [mul_add, ← mul_assoc, hid]
  linarith [show 0 ≤ (K:ℝ)^2 * ε by positivity]

theorem prime_strict {q : ℕ} (hq : 0 < q) (C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ ∀ a b : ℝ, 0 < a → a < b → b ≤ 2*a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ ξ : ℕ → ℂ, Twist q ξ →
      ∀ u : ℝ, t ≤ |u| → |u| ≤ (X:ℝ)^C →
      ‖∑ p ∈ band X a b with p.Prime,
        ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p‖ ≤ D*(b-a)+ε := by
  obtain ⟨M,hM,hupper⟩ := harmonic_upper
  obtain ⟨K,hK⟩ := exists_nat_gt (4*M)
  have hk : 0 < K := Nat.cast_pos.mp (by linarith : 0 < (K:ℝ))
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  refine ⟨1 - 1/(4*(K:ℝ)^2), ?_, ?_, ?_⟩
  · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  · exact sub_lt_self _ (by positivity)
  intro a b ha hab hb ε he
  filter_upwards [hupper a a ha le_rfl,
    peak_prime_upper hk hK.le hM ha hab.le hb C hq ht he,
    mertens_band (half_pos he),eventually_ge_atTop 2] with X hu hp hm hX
  obtain ⟨R,c,hc⟩ := hu
  intro ξ hξ u hut hu'
  let S := (band X a b).filter Nat.Prime
  let w (p : ℕ) := log (p:ℝ) / log (X:ℝ) / p
  let f (p : ℕ) := ξ p * phase (u * log (p:ℝ))
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hw (p : ℕ) (h : p ∈ S) : 0 ≤ w p := by
    have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast (mem_filter.mp h).2.one_lt)
    have hl' := Real.log_pos hx
    unfold w
    positivity
  have hf (p : ℕ) (_ : p ∈ S) : ‖f p‖ ≤ 1 := by
    rw [show f p = _ from rfl,norm_mul,norm_phase,mul_one]
    exact hξ.bound p
  have heq : (∑ p ∈ band X a b with p.Prime,
      ((log (p:ℝ) / log (X:ℝ) : ℝ) : ℂ) * ξ p * signal u p) =
      ∑ p ∈ S, (w p:ℂ) * f p := by
    apply sum_congr rfl
    intro p _
    unfold signal f w
    push_cast
    ring
  have hm' : (∑ p ∈ S, w p) ≤ b-a + ε/2 := by
    have := (abs_le.mp (hm a b ha.le hab.le)).2
    unfold S w
    linarith
  rw [heq]
  apply peak_strict_arithmetic hk he hm'
  apply peak_norm_le S w f hk hw hf
  intro α hα
  have h := hp R c hc _ ((Twist.const hα q).mul hξ) u hut hu'
  simp only [f]
  simpa only [mul_assoc] using h

end Erdos470.Elementary
end
