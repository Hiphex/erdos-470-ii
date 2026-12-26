import GridTail

/-!
# The hyperbolic family of four-point correlations

A Fourier estimate for integer shifts of the form floor(abX/u). The
support, first differences, band sizes, rational grid and losses are all
finite. The cancellation input is required only for a finite list of
quadratic phases.
-/

open Finset
noncomputable section
namespace PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {B : ℕ} {X F L R E ρ : ℝ}
    {f : ZMod N → ℂ} {U V : Finset (ZMod N)} {S : ZMod N → Finset ℕ}

def vShift (X : ℝ) (a b : ℕ) (u : ZMod N) := ⌊(a:ℝ)*b*X/u.val⌋₊

/-- This uses cyclic means for the correlations and no normalization
of the sum over a,b. -/
def hyperbola (X : ℝ) (f : ZMod N → ℂ) (V : Finset (ZMod N))
    (S : ZMod N → Finset ℕ) (B : ℕ) :=
  ∑ u ∈ V, (u.val:ℂ)⁻¹ * ∑ a ∈ S u, ∑ b ∈ Icc 1 B,
    corr (pair f u) (pair f u) (vShift X a b u : ZMod N)

private def floorWeight (X : ℝ) (S : ZMod N → Finset ℕ) (B : ℕ)
    (u k : ZMod N) :=
  (u.val:ℂ)⁻¹ * ∑ a ∈ S u, ∑ b ∈ Icc 1 B,
    phase (-(k.valMinAbs:ℝ) * (vShift X a b u:ℝ) / N)

private lemma char_floor (k : ZMod N) (v : ℕ) :
    ZMod.stdAddChar (-(k * (v:ZMod N))) = phase (-(k.valMinAbs:ℝ)*v/N) := by
  have he := stdAddChar_int N (-k.valMinAbs * v)
  push_cast at he
  rwa [neg_mul] at he

private lemma hyperbola_eq (X : ℝ) (f : ZMod N → ℂ) (V : Finset (ZMod N))
    (S : ZMod N → Finset ℕ) (B : ℕ) :
    hyperbola X f V S B =
    ∑ u ∈ V, ∑ k : ZMod N, (mass f u k:ℂ) * floorWeight X S B u k := by
  refine sum_congr rfl fun u _ => ?_
  simp only [autocorr_eq, char_floor, mass, floorWeight, mul_sum]
  simp_rw [sum_comm (t := (univ:Finset (ZMod N)))]
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

omit [NeZero N] in
private lemma rectangle_norm_le {s : Finset ℕ} {z : ℕ → ℕ → ℂ}
    {u : ZMod N} (hu : 0 < u.val) (hsize : (s.card:ℝ) ≤ ρ * u.val)
    (hE : 0 ≤ E) (hz : ∀ a b, ‖z a b‖ ≤ E) :
    ‖(u.val:ℂ)⁻¹ * ∑ a ∈ s, ∑ b ∈ Icc 1 B, z a b‖ ≤ ρ * B * E := by
  have hpu : 0 < (u.val:ℝ) := by exact_mod_cast hu
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have he (a : ℕ) : ‖∑ b ∈ Icc 1 B, z a b‖ ≤ (B:ℝ)*E := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ E (fun b _ => hz a b)).trans_eq
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hw : ‖∑ a ∈ s, ∑ b ∈ Icc 1 B, z a b‖ ≤ ρ * u.val * (B*E) := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ _ (fun a _ => he a)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hsize (by positivity)
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (u.val:ℝ)⁻¹)).trans_eq
  field_simp

omit [NeZero N] in
private lemma floorWeight_le {u : ZMod N} (hu : 0 < u.val)
    (hsize : ((S u).card:ℝ) ≤ ρ * u.val) (X : ℝ) (B : ℕ) (k : ZMod N) :
    ‖floorWeight X S B u k‖ ≤ ρ * B := by
  rw [← mul_one (ρ * B)]
  exact rectangle_norm_le hu hsize zero_le_one (fun _ _ => (norm_phase _).le)

private lemma floor_phase_error (hX : 0 ≤ X) {k : ZMod N} (hk : k ∈ band N R)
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
  exact (mul_le_of_le_one_right (abs_nonneg _) hdist).trans (mem_band.mp hk)

private lemma weight_error (hX : 0 ≤ X) (hR : 0 < R) {u k : ZMod N}
    (hu : 0 < u.val) (hsize : ((S u).card:ℝ) ≤ ρ * u.val) (hk : k ∈ band N R)
    (B : ℕ) :
    ‖floorWeight X S B u k - spectralWeight X S B ZMod.valMinAbs u k‖ ≤
      ρ * B * (2*Real.pi*(R/N)) := by
  rw [floorWeight, spectralWeight, kernel, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  exact rectangle_norm_le hu hsize (by positivity) (fun a b => floor_phase_error hX hk a b u)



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
def rowLoss (N B : ℕ) (ρ F L R : ℝ) :=
  ρ * B * ((2*F*L)/(4*R/N))^2 + ρ * B * (2*Real.pi*(R/N)) * F^4

private lemma row_error (hX : 0 ≤ X) (hR : 0 < R)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hρ : 0 ≤ ρ) {u : ZMod N} (hu : 0 < u.val)
    (hsize : ((S u).card:ℝ) ≤ ρ * u.val) (B : ℕ) :
    ‖(∑ k : ZMod N, (mass f u k:ℂ) * floorWeight X S B u k) -
      (∑ k ∈ band N R, (mass f u k:ℂ) * spectralWeight X S B ZMod.valMinAbs u k)‖ ≤
    rowLoss N B ρ F L R := by
  rw [← sum_sdiff (subset_univ (band N R)), add_sub_assoc, rowLoss]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply weighted_mass (by positivity) (fun k _ => floorWeight_le hu hsize X B k)
    exact energy_outside_band hR (diff_pair_bound hF hf hd u)
  · simp only [← sum_sub_distrib, ← mul_sub]
    exact weighted_mass (by positivity) (fun k hk => weight_error hX hR hu hsize hk B)
      (mass_le hF hf u _)

def gridLoss (V U : Finset (ZMod N)) (B : ℕ) (ρ F L R : ℝ) :=
  ((V \ U).card:ℝ) * (ρ*B*F^4) + U.card * rowLoss N B ρ F L R

/-- Replace the integer hyperbola correlations by the sum over retained
frequencies, allowing an arbitrary cutoff on the shift rows. -/
theorem hyperbola_error (hX : 0 ≤ X) (hR : 0 < R)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hUV : U ⊆ V) (hpos : ∀ u ∈ V, 0 < u.val)
    (hρ : 0 ≤ ρ) (hsize : ∀ u ∈ V, ((S u).card:ℝ) ≤ ρ * u.val) (B : ℕ) :
    ‖hyperbola X f V S B - spectralSum X f U (band N R) S B ZMod.valMinAbs‖ ≤
    gridLoss V U B ρ F L R := by
  rw [hyperbola_eq, ← sum_sdiff hUV, add_sub_assoc, gridLoss]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u hu => ?_
    have hv := (mem_sdiff.mp hu).1
    exact weighted_mass (by positivity)
      (fun k _ => floorWeight_le (hpos u hv) (hsize u hv) X B k) (mass_le hF hf u _)
  · rw [spectralSum, ← sum_sub_distrib, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _
      fun u hu => row_error hX hR hF hf hd hρ (hpos u (hUV hu)) (hsize u (hUV hu)) _)



/-! ## The finite hyperbola bound -/

/-- Free cutoffs for the finite estimate. The three integer cutoffs bound
the denominator, absolute numerator and integer frequency offset. -/
structure Parameters where
  T : ℝ
  Ω : ℝ
  freq : ℝ
  chirpFreq : ℝ
  denom : ℕ
  num : ℕ
  offset : ℕ

/-- Scalar inequalities for the cutoffs. Here F bounds the weight, L its
first difference, and E the normalized quadratic exponential sums. -/
structure Admissible (p : Parameters) (X : ℝ) (A B : ℕ) (U : Finset (ZMod N))
    (F L E : ℝ) : Prop where
  large : 1 ≤ p.T
  sideA : 2*p.T ≤ A
  sideB : 12*p.T^3 ≤ B
  denom : 2*p.T ≤ p.denom
  num : 2*p.T*p.Ω + radius A B p.T ≤ p.num
  freq : 0 < p.freq
  angle : ∀ u ∈ U, p.freq * X ≤ p.Ω * (N * (u.val:ℝ))
  offset : ∀ u ∈ U, radius A B p.T * (N * (u.val:ℝ) / X) + 1/2 ≤ p.offset
  chirpFreq : 0 < p.chirpFreq
  variation : L + F * (2*Real.pi * ((p.num/X) * N)) ≤ (4*p.chirpFreq/N)*E

/-- The only cancellation hypothesis used in the finite hyperbola estimate. -/
def CentralBound (p : Parameters) (X : ℝ) (f : ZMod N → ℂ) (E : ℝ) :=
  ∀ q ∈ fractions p.denom p.num, ∀ k ∈ band N p.chirpFreq,
    ‖hat (chirp (slope X q) f) k‖ ≤ E

def hyperLoss (p : Parameters) (V U : Finset (ZMod N)) (A B : ℕ) (ρ F L E : ℝ) :=
  gridLoss V U B ρ F L p.freq +
    ((2*A*B/p.T) * (∑ u ∈ U, (u.val:ℝ)⁻¹) * F^4 +
      ρ * B * (((p.denom:ℝ)*(2*p.num+1)) * (2*p.offset+1) *
        (Real.exp (4*Real.pi) * (E^2 * (N * F^2)))))

private lemma slope_le {Q M : ℕ} {q : ℕ × ℤ} (hX : 0 < X) (hq : q ∈ fractions Q M) :
    |slope X q| ≤ M / X := by
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  have hn : (1:ℝ) ≤ q.1 := by exact_mod_cast (mem_Icc.mp hq₁).1
  rw [slope, abs_div, abs_neg, abs_of_pos (show 0 < q.1*X by positivity)]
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
theorem hyperbola_bound {p : Parameters} {A : ℕ}
    (hX : 0 < X) (had : Admissible p X A B U F L E)
    (hF : 0 ≤ F) (hf : ∀ t, ‖f t‖ ≤ F) (hd : ∀ t, ‖diff f t‖ ≤ L)
    (hpad : ∀ t, f t ≠ 0 → t.val + 1 < N) (hwrap : NoWrap f U)
    (hUV : U ⊆ V) (hpos : ∀ u ∈ V, 0 < u.val)
    (hs : ∀ u ∈ U, S u ⊆ Icc 1 A)
    (hρ : 0 ≤ ρ) (hsize : ∀ u ∈ V, ((S u).card:ℝ) ≤ ρ * u.val)
    (hp : CentralBound p X f E) :
    ‖hyperbola X f V S B‖ ≤ hyperLoss p V U A B ρ F L E := by
  have hp' (q : ℕ × ℤ) (hq : q ∈ fractions p.denom p.num) :
      ∀ k, ‖hat (chirp (slope X q) f) k‖ ≤ E :=
    chirp_of_band (slope_le hX hq) hF hf hpad hd had.chirpFreq had.variation (hp q hq)
  have hΩ (u : ZMod N) (hu : u ∈ U) (k : ZMod N) (hk : k ∈ band N p.freq) :
      |angle X u k.valMinAbs| ≤ p.Ω := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hpu : 0 < (u.val:ℝ) := by exact_mod_cast hpos _ (hUV hu)
    rw [angle, abs_div, abs_mul, abs_neg, abs_of_pos hX,
      abs_of_pos (show 0 < N * (u.val:ℝ) by positivity), div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mem_band.mp hk) hX.le).trans (had.angle _ hu)
  have hspec := spectral_bound hX had.large had.sideA had.sideB had.denom had.num hwrap
    hF hf (fun u hu => hpos u (hUV hu)) S hs hρ (fun u hu => hsize u (hUV hu))
    ZMod.valMinAbs (fun k _ => ZMod.coe_valMinAbs k) hΩ had.offset hp'
  have herr := hyperbola_error hX.le had.freq hF hf hd hUV hpos hρ hsize B
  apply (norm_le_norm_sub_add _ _).trans
  rw [hyperLoss]
  apply add_le_add herr
  apply hspec.trans
  apply add_le_add (le_refl _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (strip_energy_le hf)
    (by positivity)) (by positivity)

#print axioms hyperbola_error
#print axioms hyperbola_bound

end PrimeReduction.Cyclic
end
