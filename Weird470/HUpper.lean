module

public import Weird470.HSieve

/-!
# Brun weights at fixed logarithmic scales
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

structure HarmonicUpper (X z : ℕ) (a B : ℝ) (R : ℕ) (c : ℕ → ℝ) : Prop where
  level : (R:ℝ) ≤ (X:ℝ)^(a/3)
  upper : ∀ n, rho z n ≤ divisorSum R c n
  mass : (∑ d ∈ Icc 1 R, |c d|) ≤ R
  bound : ∀ d, |c d| ≤ 1
  mean : average R c ≤ B / log (X:ℝ)

structure HarmonicError (X z : ℕ) (B : ℝ) (R : ℕ) (c v : ℕ → ℝ) : Prop where
  error : ∀ n, divisorSum R c n - rho z n ≤ divisorSum R v n
  mass : (∑ d ∈ Icc 1 R, |v d|) ≤ R
  mean : average R v ≤ B / log (X:ℝ)

variable {X z R q : ℕ} {a b δ B D : ℝ} {c v : ℕ → ℝ} {ξ : ℕ → ℂ}

theorem HarmonicUpper.nonneg (h : HarmonicUpper X z a B R c) (n : ℕ) :
    0 ≤ divisorSum R c n := (rho_nonneg z n).trans (h.upper n)

theorem HarmonicError.nonneg (h : HarmonicError X z D R c v) (h' : HarmonicUpper X z a B R c)
    (n : ℕ) : 0 ≤ divisorSum R v n :=
  (sub_nonneg.mpr (h'.upper n)).trans (h.error n)

theorem HarmonicUpper.enlarge (h : HarmonicUpper X z a B R c) {y : ℕ} (hy : z ≤ y) :
    HarmonicUpper X y a B R c :=
  ⟨h.level, fun n => (rho_mono hy n).trans (h.upper n), h.mass,h.bound,h.mean⟩

theorem harmonic_weights : ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ δ a : ℝ, 0 < δ → δ * (20*L : ℕ) ≤ a/3 →
    ∀ᶠ X : ℕ in atTop, ∃ R c v,
      HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ a (8/δ) R c ∧
      HarmonicError X ⌊(X:ℝ)^δ⌋₊ (4*exp (-(L:ℝ))/δ) R c v := by
  obtain ⟨L₀,h₀,h⟩ := bounded_weights 1 le_rfl
  refine ⟨L₀,h₀,?_⟩
  intro L hL δ a hd ha
  filter_upwards [pow_eventually 2 hd, eventually_ge_atTop 2] with X hX hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have hw := log_pos hx'
  let z := ⌊(X:ℝ)^δ⌋₊
  let R := ⌊(X:ℝ)^(a/3)⌋₊
  have hz : 2 ≤ z := Nat.le_floor (by simpa using hX)
  have hr : z^(20*L) ≤ R := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^δ))
      _).trans ?_
    rw [← rpow_mul_natCast hp.le]
    exact rpow_le_rpow_of_exponent_le hx'.le ha
  obtain ⟨c,v,hw',hc⟩ := h hz hL hr
  have hlog : δ * log (X:ℝ) ≤ log ((z:ℝ)+1) := by
    rw [← log_rpow hp]
    exact log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  refine ⟨R,c,v,⟨Nat.floor_le (by positivity),hw'.upper,hw'.mass,hc,?_⟩,
    ⟨hw'.error,hw'.err_mass,?_⟩⟩
  · rw [div_div]
    exact hw'.mean.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog)
  · have he := hw'.err_mean
    rw [neg_one_mul] at he
    rw [div_div]
    exact he.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog)


theorem harmonic_upper : ∃ K : ℝ, 1 ≤ K ∧ ∀ a δ : ℝ, 0 < a → a ≤ δ →
    ∀ᶠ X : ℕ in atTop, ∃ R c, HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ a (K/a) R c := by
  obtain ⟨L,hL,h⟩ := harmonic_weights
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl' : 0 < (L:ℝ) := by linarith
  refine ⟨480 * L,by linarith,?_⟩
  intro a δ ha hd
  let e := a/(60*L)
  have he : 0 < e := by unfold e; positivity
  have hed : e ≤ δ := by
    exact (div_le_self ha.le (by linarith : 1 ≤ 60*(L:ℝ))).trans hd
  have h₁ : e * (20*L:ℕ) ≤ a/3 := by
    unfold e
    push_cast
    exact le_of_eq (by field_simp; ring)
  filter_upwards [h L le_rfl e a he h₁, eventually_ge_atTop 1] with X hX hx
  obtain ⟨R,c,v,hc,_⟩ := hX
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  rw [show 480 * (L:ℝ) / a = 8 / e by unfold e; field_simp; ring]
  exact ⟨R,c,hc.enlarge (Nat.floor_mono (rpow_le_rpow_of_exponent_le hx' hed))⟩

theorem harmonic_upper_mass (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ z R : ℕ, ∀ c,
      HarmonicUpper X z a B R c →
      (∑ n ∈ band X a b, divisorSum R c n / n) ≤ B * (b-a) + (X:ℝ)^(-(a/3)) := by
  filter_upwards [sieve_mass_eventually ha hB, eventually_ge_atTop 2] with X h hx
  intro z R c hc
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have h₁ := h _ _ le_rfl (rpow_le_rpow_of_exponent_le hx'.le hab)
    R hc.level c hc.nonneg hc.mass hc.mean
  rw [band_eq_block]
  exact h₁.trans_eq (by rw [log_rpow hp, log_rpow hp, ← sub_mul,
    mul_div_cancel_right₀ _ (log_pos hx').ne'])

theorem harmonic_upper_self (hδ : 0 < δ) (ha : δ ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∃ R c,
      HarmonicUpper X ⌊(X:ℝ)^δ⌋₊ a B R c := by
  obtain ⟨K,hK,h⟩ := harmonic_upper
  have hk : 0 < K := by linarith
  refine ⟨K/δ,by positivity,?_⟩
  filter_upwards [h δ δ hδ le_rfl,eventually_ge_atTop 1] with X hX hx
  obtain ⟨R,c,hc⟩ := hX
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  refine ⟨R,c,hc.level.trans ?_,hc.upper,hc.mass,hc.bound,hc.mean⟩
  exact rpow_le_rpow_of_exponent_le hx' (by linarith)


/-- A nonnegative harmonic majorant with an oscillatory kernel estimate. -/
theorem harmonic_kernel (hδ : 0 < δ) (ha : δ ≤ a) (hab : a ≤ b) :
    ∃ H D κ : ℝ, 0 < H ∧ 0 < D ∧ 0 < κ ∧
      ∀ᶠ X : ℕ in atTop, ∃ w : ℕ → ℝ,
        (∀ n, 0 ≤ w n) ∧ (∀ n, rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ w n) ∧
        (∑ n ∈ band X a b, w n) ≤ H ∧
        ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
          ‖∑ n ∈ band X a b, (w n:ℂ) * phase (v * log (n:ℝ))‖ ≤
            D / (1 + log (X:ℝ)*|v|) + (X:ℝ)^(-κ) := by
  obtain ⟨B,hB,h⟩ := harmonic_upper_self hδ ha
  have ha' := hδ.trans_le ha
  have hb := ha'.trans_le hab
  obtain ⟨κ,hκ,hk⟩ := sieve_kernel ha' hb.le hB.le 0.34 (by decide : 0 < 1)
  have h₁ := harmonic_upper_mass ha' hab hB.le
  have h₂ := neg_power_eventually (by positivity : 0 < a/3) zero_lt_one
  refine ⟨B*(b-a)+1, B*(b+7), κ, by nlinarith, by positivity, hκ, ?_⟩
  filter_upwards [h,hk,h₁,h₂,eventually_ge_atTop 1] with X h hk h₁ h₂ hx
  obtain ⟨R,c,hc⟩ := h
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  refine ⟨fun n => divisorSum R c n / n,fun n => div_nonneg (hc.nonneg _) (by positivity),
    fun n => div_le_div_of_nonneg_right (hc.upper _) (by positivity),
    (h₁ _ _ _ hc).trans (add_le_add le_rfl h₂),?_⟩
  intro v hv
  have h₃ := hk _ _ le_rfl (rpow_le_rpow_of_exponent_le hx' hab) le_rfl R hc.level c
    hc.bound hc.nonneg hc.mass hc.mean _ (Twist.one 1) v hv
  rw [band_eq_block]
  unfold sieveSum signal at h₃
  refine le_trans (le_of_eq ?_) h₃
  apply congrArg (fun z : ℂ => ‖z‖)
  exact sum_congr rfl (fun n _ => by push_cast; ring)

end Erdos470.Elementary
end
