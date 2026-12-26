import Cyclic

/-!
# Normalized finite Fourier identities

These bounds use only finite sums. The correlation below conjugates the
second factor. Its normalized squared norm is a sum of products of the
two Fourier energies.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N]

/-- Normalized Fourier inversion. -/
theorem inversion (f : ZMod N → ℂ) (t : ZMod N) :
    f t = ∑ k : ZMod N, ZMod.stdAddChar (k*t) * hat f k := by
  have h := ZMod.invDFT_apply (ZMod.dft f) t
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, hat]
  ring

def corr (f p : ZMod N → ℂ) (u : ZMod N) : ℂ :=
  (N:ℂ)⁻¹ * ∑ t : ZMod N, f t * conj (p (t+u))

private lemma conj_inv (p : ZMod N → ℂ) (t u : ZMod N) :
    conj (p (t+u)) = ∑ k : ZMod N,
      ZMod.stdAddChar (-(t*k)) * conj (hat p k) * ZMod.stdAddChar (-(k*u)) := by
  rw [inversion p (t+u), map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, conj_stdAddChar, mul_add, mul_comm k t, neg_add, AddChar.map_add_eq_mul]
  ring

theorem corr_eq (f p : ZMod N → ℂ) (u : ZMod N) :
    corr f p u = ∑ k : ZMod N, hat f k * conj (hat p k) * ZMod.stdAddChar (-(k*u)) := by
  rw [corr]
  simp only [conj_inv, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [hat_apply f]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  ring

private lemma ofReal_sq (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem parseval (f : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖hat f k‖^2 = (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖f t‖^2 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, ofReal_sq, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  simpa only [corr, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, add_zero] using
    (corr_eq f f 0).symm

private lemma dft_energy (f : ZMod N → ℂ) :
    (N:ℝ)⁻¹ * ∑ k : ZMod N, ‖ZMod.dft f k‖^2 = ∑ t : ZMod N, ‖f t‖^2 := by
  have h := parseval f
  simp only [hat, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum] at h
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  apply mul_left_cancel₀ (inv_ne_zero hn)
  rw [← mul_assoc, ← sq]
  exact h

/-- Plancherel for the correlation function on all shifts. -/
theorem corr_energy (f p : ZMod N → ℂ) :
    (N:ℝ)⁻¹ * ∑ u : ZMod N, ‖corr f p u‖^2 =
      ∑ k : ZMod N, ‖hat f k‖^2 * ‖hat p k‖^2 := by
  let C (k : ZMod N) := hat f k * conj (hat p k)
  have he (u : ZMod N) : corr f p u = ZMod.dft C u := by
    rw [corr_eq, ZMod.dft_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp only [he, dft_energy, C, norm_mul, Complex.norm_conj, mul_pow]

/-- An operator norm bound uniform in the input f. -/
theorem corr_energy_le (f : ZMod N → ℂ) {p : ZMod N → ℂ} {E : ℝ}
    (hp : ∀ k, ‖hat p k‖ ≤ E) :
    ∑ u : ZMod N, ‖corr f p u‖^2 ≤ E^2 * ∑ t : ZMod N, ‖f t‖^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hn)
  rw [corr_energy, mul_left_comm, ← parseval, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp k) 2)
    (sq_nonneg _)

/-- Fourier expansion of a self-correlation. -/
theorem autocorr_eq (f : ZMod N → ℂ) (u : ZMod N) :
    corr f f u = ∑ k : ZMod N, (↑(‖hat f k‖^2) : ℂ) * ZMod.stdAddChar (-(k*u)) := by
  simp only [corr_eq, ofReal_sq]



/-! ## Discrete differences -/

theorem hat_shift (f : ZMod N → ℂ) (u k : ZMod N) :
    hat (fun t => f (t+u)) k = ZMod.stdAddChar (u*k) * hat f k := by
  rw [hat_apply, hat_apply, mul_left_comm (ZMod.stdAddChar _)]
  congr 1
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro t
  change ZMod.stdAddChar (-(t*k)) * f (t+u) = ZMod.stdAddChar (u*k) *
    (ZMod.stdAddChar (-((t+u)*k)) * f (t+u))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, show u*k + -((t+u)*k) = -(t*k) by ring]

def diff (f : ZMod N → ℂ) (t : ZMod N) := f (t+1) - f t

theorem hat_diff (f : ZMod N → ℂ) (k : ZMod N) :
    hat (diff f) k = (ZMod.stdAddChar k - 1) * hat f k := by
  have he : diff f = (fun t => f (t+1)) - f := rfl
  have hh : hat (diff f) k = hat (fun t => f (t+1)) k - hat f k := by
    simp only [he, hat, map_sub, Pi.sub_apply, mul_sub]
  rw [hh, hat_shift, one_mul, sub_mul, one_mul]

theorem diff_energy (f : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.stdAddChar k - 1‖^2 * ‖hat f k‖^2 =
    (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖diff f t‖^2 := by
  simpa only [hat_diff, norm_mul, mul_pow] using parseval (diff f)

theorem norm_hat_le (f : ZMod N → ℂ) (k : ZMod N) :
    ‖hat f k‖ ≤ (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖f t‖ := by
  rw [hat_apply, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, norm_stdAddChar, one_mul])

theorem variation_bound (f : ZMod N → ℂ) (k : ZMod N) :
    ‖ZMod.stdAddChar k - 1‖ * ‖hat f k‖ ≤ (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖diff f t‖ := by
  simpa only [hat_diff, norm_mul] using norm_hat_le (diff f) k

/-- A tail estimate on any set of frequencies away from zero, measured
using chord distance on the unit circle. -/
theorem tail_energy (f : ZMod N → ℂ) (S : Finset (ZMod N)) {r : ℝ}
    (hr : 0 ≤ r) (hS : ∀ k ∈ S, r ≤ ‖ZMod.stdAddChar k - 1‖) :
    r^2 * (∑ k ∈ S, ‖hat f k‖^2) ≤
      (N:ℝ)⁻¹ * ∑ t : ZMod N, ‖diff f t‖^2 := by
  rw [← diff_energy, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (hS k hk) 2) (sq_nonneg _)

#print axioms inversion
#print axioms parseval
#print axioms corr_energy_le
#print axioms autocorr_eq
#print axioms diff_energy
#print axioms variation_bound
#print axioms tail_energy

end PrimeReduction.Cyclic
end
