import SpectralBound
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Centered frequencies and difference estimates

The band cutoff is a real number. Its complement is controlled by a
cyclic first difference. For chirped sequences the high-frequency
estimate reduces the required cancellation to a finite central band.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {F L R E : ℝ} {f : ZMod N → ℂ}

def band (N : ℕ) [NeZero N] (R : ℝ) : Finset (ZMod N) :=
  univ.filter fun k : ZMod N => |(k.valMinAbs:ℝ)| ≤ R

theorem mem_band {k : ZMod N} : k ∈ band N R ↔ |(k.valMinAbs:ℝ)| ≤ R := by
  simp [band]

private lemma N_pos (N : ℕ) [NeZero N] : 0 < (N:ℝ) :=
  by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

theorem chord_centered (k : ZMod N) :
    4 * |(k.valMinAbs:ℝ)| / N ≤ ‖ZMod.stdAddChar k - 1‖ := by
  have hn := N_pos N
  have h : |(k.valMinAbs:ℝ)/N| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have hlo : -(N:ℝ) < (k.valMinAbs:ℝ)*2 := by exact_mod_cast k.valMinAbs_mem_Ioc.1
    have hhi : (k.valMinAbs:ℝ)*2 ≤ N := by exact_mod_cast k.valMinAbs_mem_Ioc.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he := le_norm_phase_sub_one h
  rw [← stdAddChar_int, ZMod.coe_valMinAbs, abs_div, abs_of_pos hn, ← mul_div_assoc] at he
  exact he

theorem outside_chord {k : ZMod N} (hk : k ∉ band N R) :
    4*R/N ≤ ‖ZMod.stdAddChar k - 1‖ := by
  rw [mem_band] at hk
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_of_not_ge hk) (by norm_num : (0:ℝ) ≤ 4))
      (N_pos N).le).trans (chord_centered k)

/-- Uniform first differences bound the energy outside an arbitrary band. -/
theorem energy_outside_band (hR : 0 < R) (hd : ∀ t, ‖diff f t‖ ≤ L) :
    (∑ k ∈ univ \ band N R, ‖hat f k‖^2) ≤ (L / (4*R/N))^2 := by
  have hn := N_pos N
  have hlow := tail_energy f (univ \ band N R)
    (by positivity : 0 ≤ 4*R/N) (fun k hk => outside_chord (mem_sdiff.mp hk).2)
  have hhi : ∑ t : ZMod N, ‖diff f t‖^2 ≤ (N:ℝ)*L^2 := by
    simpa only [nsmul_eq_mul, card_univ, ZMod.card] using
      sum_le_card_nsmul univ (fun t => ‖diff f t‖^2) (L^2)
        (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hd t) 2)
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact hlow.trans ((mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn.le)).trans_eq
    (inv_mul_cancel_left₀ hn.ne' _))

/-- A small central band and an a priori difference bound control every
Fourier coefficient. -/
theorem all_of_band (hR : 0 < R) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hL : L ≤ (4*R/N)*E) (hlow : ∀ k ∈ band N R, ‖hat f k‖ ≤ E) :
    ∀ k, ‖hat f k‖ ≤ E := by
  intro k
  by_cases hk : k ∈ band N R
  · exact hlow _ hk
  have hn := N_pos N
  have hhi : ∑ t : ZMod N, ‖diff f t‖ ≤ (N:ℝ)*L := by
    simpa only [nsmul_eq_mul, card_univ, ZMod.card] using
      sum_le_card_nsmul univ (fun t => ‖diff f t‖) L (fun t _ => hd t)
  apply le_of_mul_le_mul_left _ (show 0 < 4*R/N by positivity)
  apply (mul_le_mul_of_nonneg_right (outside_chord hk) (norm_nonneg _)).trans
  apply (variation_bound f k).trans
  apply (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn.le)).trans
  rwa [inv_mul_cancel_left₀ hn.ne']

theorem phase_lipschitz (x y : ℝ) : ‖phase x - phase y‖ ≤ 2*Real.pi*|x-y| := by
  have he : phase x - phase y = (phase (x-y) - 1) * phase y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_phase, mul_one]
  exact norm_phase_sub_one_le _

omit [NeZero N] in
theorem diff_pair_bound (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (u t : ZMod N) : ‖diff (pair f u) t‖ ≤ 2 * F * L := by
  have he : diff (pair f u) t =
      diff f t * conj (f (t+u+1)) + f t * conj (diff f (t+u)) := by
    simp only [diff, pair, add_right_comm t 1 u, map_sub]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  exact (add_le_add
    (mul_le_mul (hd _) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (hd t)))
    (mul_le_mul (hf _) (hd _) (norm_nonneg _) hF)).trans_eq (by ring)

theorem diff_chirp_bound (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F)
    (hpad : ∀ t, f t ≠ 0 → t.val + 1 < N)
    (hd : ∀ t, ‖diff f t‖ ≤ L) (x : ℝ) (t : ZMod N) :
    ‖diff (chirp x f) t‖ ≤ L + F * (2*Real.pi * (|x| * N)) := by
  let P (s : ZMod N) := phase (x * (s.val:ℝ)^2 / 2)
  have he : diff (chirp x f) t =
      diff f t * P (t+1) + f t * (P (t+1) - P t) := by
    simp only [diff, chirp, P]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, show ‖P (t+1)‖ = 1 from norm_phase _, mul_one]
  apply add_le_add (hd t)
  by_cases hz : f t = 0
  · rw [hz, zero_mul, norm_zero]; positivity
  have hv : (t+1).val = t.val+1 := by
    simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using
      ZMod.val_natCast_of_lt (hpad _ hz)
  have ht : (t.val:ℝ)+1 ≤ N := by exact_mod_cast (hpad t hz).le
  rw [norm_mul]
  apply mul_le_mul (hf _) _ (norm_nonneg _) hF
  apply (phase_lipschitz _ _).trans
  rw [hv, Nat.cast_add, Nat.cast_one, show x*((t.val:ℝ)+1)^2/2-x*(t.val:ℝ)^2/2 =
    x*((t.val:ℝ)+1/2) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t.val:ℝ)+1/2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    (by positivity)


/-- Only the central band requires an independent quadratic-phase estimate. -/
theorem chirp_of_band {x G : ℝ} (hG : |x| ≤ G)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hpad : ∀ t, f t ≠ 0 → t.val + 1 < N)
    (hd : ∀ t, ‖diff f t‖ ≤ L) (hR : 0 < R)
    (hL : L + F * (2*Real.pi * (G * N)) ≤ (4*R/N)*E)
    (hlow : ∀ k ∈ band N R, ‖hat (chirp x f) k‖ ≤ E) :
    ∀ k, ‖hat (chirp x f) k‖ ≤ E := by
  apply all_of_band hR _ hL hlow
  intro t
  apply (diff_chirp_bound hF hf hpad hd x t).trans
  gcongr

#print axioms chord_centered
#print axioms energy_outside_band
#print axioms diff_pair_bound
#print axioms diff_chirp_bound
#print axioms chirp_of_band

end PrimeReduction.Cyclic
end
