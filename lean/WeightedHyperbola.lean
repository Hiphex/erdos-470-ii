import WeightedSpectral

/-!
# The hyperbolic family of four-point correlations

A Fourier estimate for integer shifts of the form floor(abX/u). The
support, first differences, band sizes, rational grid and losses are all
finite. The cancellation input is required only for a finite list of
quadratic phases.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {B : ℕ} {X F L R E ρ : ℝ}
    {f : ZMod N → ℂ} {U V : Finset (ZMod N)} {S : ZMod N → Finset ℕ}

variable {α β : ℕ → ℝ} {D W δ : ℝ}

/-- This uses cyclic means for the correlations and no normalization
of the sum over a,b. -/
def wHyperbola (α β : ℕ → ℝ) (X : ℝ) (f : ZMod N → ℂ) (V : Finset (ZMod N))
    (S : ZMod N → Finset ℕ) (B : ℕ) :=
  ∑ u ∈ V, (u.val:ℂ)⁻¹ * ∑ a ∈ S u, ∑ b ∈ Icc 1 B,
    (α a:ℂ) * β b * corr (pair f u) (pair f u) (vShift X a b u : ZMod N)

private def wFloorWeight (α β : ℕ → ℝ) (X : ℝ) (S : ZMod N → Finset ℕ) (B : ℕ)
    (u k : ZMod N) :=
  (u.val:ℂ)⁻¹ * ∑ a ∈ S u, ∑ b ∈ Icc 1 B,
    (α a:ℂ) * β b * phase (-(k.valMinAbs:ℝ) * (vShift X a b u:ℝ) / N)

private lemma char_floor (k : ZMod N) (v : ℕ) :
    ZMod.stdAddChar (-(k * (v:ZMod N))) = phase (-(k.valMinAbs:ℝ)*v/N) := by
  have he := stdAddChar_int N (-k.valMinAbs * v)
  push_cast at he
  rwa [neg_mul] at he

private lemma wHyperbola_eq (X : ℝ) (f : ZMod N → ℂ) (V : Finset (ZMod N))
    (S : ZMod N → Finset ℕ) (B : ℕ) :
    wHyperbola α β X f V S B =
    ∑ u ∈ V, ∑ k : ZMod N, (mass f u k:ℂ) * wFloorWeight α β X S B u k := by
  refine sum_congr rfl fun u _ => ?_
  simp only [autocorr_eq, char_floor, mass, wFloorWeight, mul_sum]
  simp_rw [sum_comm (t := (univ:Finset (ZMod N)))]
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

omit [NeZero N] in
private lemma floorWeight_le (X : ℝ) (u k : ZMod N) :
    ‖wFloorWeight α β X S B u k‖ ≤ rowSize α β (S u) B u.val := by
  rw [← mul_one (rowSize _ _ _ _ _)]
  exact rectangle_norm α β B (fun _ _ => (norm_phase _).le)

private lemma floor_phase_error (hX : 0 ≤ X) {k : ZMod N} (hk : k ∈ PrimeReduction.Cyclic.band N R)
    (a b : ℕ) (u : ZMod N) :
    ‖phase (-(k.valMinAbs:ℝ) * (vShift X a b u:ℝ) / N) -
      phase ((b:ℝ)*(a*angle X u k.valMinAbs))‖ ≤ 2*Real.pi*(R/N) := by
  let t := (a:ℝ)*b*X/u.val
  have ht : 0 ≤ t := by unfold t; positivity
  have hdist : |t-(vShift X a b u:ℝ)| ≤ 1 := by
    change |t-(⌊t⌋₊:ℝ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  apply (phase_lipschitz _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : -(k.valMinAbs:ℝ) * (vShift X a b u:ℝ) / N -
      b * (a*angle X u k.valMinAbs) = k.valMinAbs * (t - (vShift X a b u:ℝ)) / N := by
    simp only [angle, t, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ (N:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_right (abs_nonneg _) hdist).trans (PrimeReduction.Cyclic.mem_band.mp hk)

private lemma weight_error (hX : 0 ≤ X) (hR : 0 < R) {u k : ZMod N}
    (hsize : rowSize α β (S u) B u.val ≤ ρ) (hk : k ∈ PrimeReduction.Cyclic.band N R) :
    ‖wFloorWeight α β X S B u k - wSpectralWeight α β X S B ZMod.valMinAbs u k‖ ≤
      ρ * (2*Real.pi*(R/N)) := by
  rw [wFloorWeight, wSpectralWeight, wKernel, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← mul_sub]
  exact (rectangle_norm α β B (fun a b => floor_phase_error hX hk a b u)).trans
    (mul_le_mul_of_nonneg_right hsize (by positivity))



private lemma weighted_mass {D Y : ℝ} {W : ZMod N → ℂ}
    {u : ZMod N} {K : Finset (ZMod N)} (hD : 0 ≤ D)
    (hw : ∀ k ∈ K, ‖W k‖ ≤ D) (hm : ∑ k ∈ K, mass f u k ≤ Y) :
    ‖∑ k ∈ K, (mass f u k:ℂ) * W k‖ ≤ D * Y := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hD)
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul, Complex.norm_of_nonneg (mass_nonneg _ _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hw _ hk) (mass_nonneg _ _ _)

/-- Error per retained row, containing a Fourier tail and a phase rounding. -/
def wRowLoss (N : ℕ) (ρ F L R : ℝ) :=
  ρ * ((2*F*L)/(4*R/N))^2 + ρ * (2*Real.pi*(R/N)) * F^4

private lemma row_error (hX : 0 ≤ X) (hR : 0 < R)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hρ : 0 ≤ ρ) {u : ZMod N}
    (hsize : rowSize α β (S u) B u.val ≤ ρ) :
    ‖(∑ k : ZMod N, (mass f u k:ℂ) * wFloorWeight α β X S B u k) -
      (∑ k ∈ PrimeReduction.Cyclic.band N R, (mass f u k:ℂ) * wSpectralWeight α β X S B ZMod.valMinAbs u k)‖ ≤
    wRowLoss N ρ F L R := by
  rw [← sum_sdiff (subset_univ (PrimeReduction.Cyclic.band N R)), add_sub_assoc, wRowLoss]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply weighted_mass (by positivity) (fun k _ => (floorWeight_le X u k).trans hsize)
    exact energy_outside_band hR (diff_pair_bound hF hf hd u)
  · simp only [← sum_sub_distrib, ← mul_sub]
    exact weighted_mass (by positivity) (fun k hk => weight_error hX hR hsize hk)
      (mass_le hF hf u _)

def wGridLoss (U : Finset (ZMod N)) (δ ρ F L R : ℝ) :=
  δ * F^4 + U.card * wRowLoss N ρ F L R

/-- Replace the integer hyperbola correlations by the sum over retained
frequencies, allowing an arbitrary cutoff on the shift rows. -/
theorem wHyperbola_error (hX : 0 ≤ X) (hR : 0 < R)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hUV : U ⊆ V)
    (hρ : 0 ≤ ρ) (hsize : ∀ u ∈ U, rowSize α β (S u) B u.val ≤ ρ)
    (hdiscard : ∑ u ∈ V \ U, rowSize α β (S u) B u.val ≤ δ) :
    ‖wHyperbola α β X f V S B - wSpectralSum α β X f U (PrimeReduction.Cyclic.band N R) S B ZMod.valMinAbs‖ ≤
    wGridLoss U δ ρ F L R := by
  rw [wHyperbola_eq, ← sum_sdiff hUV, add_sub_assoc, wGridLoss]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hdiscard (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    exact weighted_mass (rowSize_nonneg _ _ _ _ _)
      (fun k _ => floorWeight_le X u k) (mass_le hF hf u _)
  · rw [wSpectralSum, ← sum_sub_distrib, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _
      fun u hu => row_error hX hR hF hf hd hρ (hsize u hu))



/-! ## The finite hyperbola bound -/

def wHyperLoss (p : Parameters) (U : Finset (ZMod N)) (A B : ℕ) (D W δ ρ F L E : ℝ) :=
  wGridLoss U δ ρ F L p.freq +
    ((3*W*A*B/D) * (∑ u ∈ U, (u.val:ℝ)⁻¹) * F^4 +
      ρ * (((p.denom:ℝ)*(2*p.num+1)) * (2*p.offset+1) *
        (Real.exp (4*Real.pi) * (E^2 * (N * F^2)))))

private lemma slope_le {Q M : ℕ} {q : ℕ × ℤ} (hX : 0 < X) (hq : q ∈ fractions Q M) :
    |slope X q| ≤ M / X := by
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  have hn : (1:ℝ) ≤ q.1 := by exact_mod_cast (mem_Icc.mp hq₁).1
  rw [PrimeReduction.Cyclic.slope, abs_div, abs_neg, abs_of_pos (show 0 < q.1*X by positivity)]
  apply (div_le_div_of_nonneg_right (mem_offsets.mp hq₂) (by positivity : 0 ≤ q.1*X)).trans
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hX (le_mul_of_one_le_left hX.le hn)

private lemma strip_energy_le (hf : ∀ t, ‖f t‖ ≤ F) :
    stripEnergy E f ≤ Real.exp (4*Real.pi) * (E^2 * (N * F^2)) := by
  unfold stripEnergy
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [nsmul_eq_mul, card_univ, ZMod.card] using
    sum_le_card_nsmul univ (fun t => ‖f t‖^2) (F^2)
      (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hf t) 2)

/-- All frequency cancellations except a finite list of quadratic-phase
sums have been discharged. There is no primality assumption on f. -/
theorem wHyperbola_bound {p : Parameters} {A : ℕ}
    (hX : 0 < X) (had : Admissible p X A B U F L E)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hpad : ∀ t, f t ≠ 0 → t.val + 1 < N) (hwrap : NoWrap f U)
    (hUV : U ⊆ V) (hpos : ∀ u ∈ V, 0 < u.val)
    (hs : ∀ u ∈ U, S u ⊆ Icc 1 A)
    (hρ : 0 ≤ ρ) (hsize : ∀ u ∈ U, rowSize α β (S u) B u.val ≤ ρ)
    (hdiscard : ∑ u ∈ V \ U, rowSize α β (S u) B u.val ≤ δ)
    (hW : 1 ≤ W) (ha : ShiftWeight A W α) (hb : ShiftWeight B W β)
    (hD : 1 ≤ D) (he : p.T = D^2)
    (hp : CentralBound p X f E) :
    ‖wHyperbola α β X f V S B‖ ≤ wHyperLoss p U A B D W δ ρ F L E := by
  have hp' (q : ℕ × ℤ) (hq : q ∈ fractions p.denom p.num) :
      ∀ k, ‖hat (chirp (slope X q) f) k‖ ≤ E :=
    chirp_of_band (slope_le hX hq) hF hf hpad hd had.chirpFreq had.variation (hp q hq)
  have hΩ (u : ZMod N) (hu : u ∈ U) (k : ZMod N) (hk : k ∈ PrimeReduction.Cyclic.band N p.freq) :
      |angle X u k.valMinAbs| ≤ p.Ω := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hpu : 0 < (u.val:ℝ) := by exact_mod_cast hpos _ (hUV hu)
    rw [angle, abs_div, abs_mul, abs_neg, abs_of_pos hX,
      abs_of_pos (show 0 < N * (u.val:ℝ) by positivity), div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (PrimeReduction.Cyclic.mem_band.mp hk) hX.le).trans (had.angle _ hu)
  have hspec := wSpectral_bound hX hD hW ha hb (he ▸ had.sideA : 2*D^2 ≤ A)
    (by rw [← he]; exact had.sideB) (Q := p.denom) (L := p.num) (Ω := p.Ω) (P := p.offset)
    (by rw [← he]; exact had.denom) (by rw [← he]; exact had.num) hwrap
    hF hf (fun u hu => hpos u (hUV hu)) S hs hρ hsize
    ZMod.valMinAbs (fun k _ => ZMod.coe_valMinAbs k) hΩ (by rw [← he]; exact had.offset) hp'
  have herr := wHyperbola_error hX.le had.freq hF hf hd hUV hρ hsize hdiscard
  apply (norm_le_norm_sub_add _ _).trans
  rw [wHyperLoss]
  apply add_le_add herr
  apply hspec.trans
  apply add_le_add (le_refl _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (strip_energy_le hf)
    (by positivity)) (by positivity)

#print axioms wHyperbola_error
#print axioms wHyperbola_bound

end Erdos470.Elementary
end

