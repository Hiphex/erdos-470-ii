module

public import Weird470.HUpper
public import Weird470.Mertens

/-!
# Mertens on moving logarithmic intervals
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace Erdos470.Elementary

variable {X : ℕ} {a b t : ℝ}

theorem band_prefix (X : ℕ) (a b : ℝ) {M : Type} [AddCommMonoid M] (f : ℕ → M)
    (hx : 1 ≤ (X:ℝ)) (hab : a ≤ b) :
    (∑ n ∈ Icc 1 ⌊(X:ℝ)^a⌋₊, f n) + ∑ n ∈ band X a b, f n =
      ∑ n ∈ Icc 1 ⌊(X:ℝ)^b⌋₊, f n := by
  have h₁ (n : ℕ) : Icc 1 n = Ico 1 (n+1) := by ext i; simp
  rw [h₁,h₁,band_eq_block,block,cut,cut]
  exact sum_Ico_consecutive f (by omega) (cut_mono (rpow_le_rpow_of_exponent_le hx hab))

theorem band_split {M : Type} [AddCommMonoid M] (f : ℕ → M)
    (hx : 1 ≤ (X:ℝ)) (hat : a ≤ t) (htb : t ≤ b) :
    (∑ n ∈ band X a t, f n) + ∑ n ∈ band X t b, f n =
      ∑ n ∈ band X a b, f n := by
  rw [band_eq_block,band_eq_block,band_eq_block]
  exact sum_Ico_consecutive f (cut_mono (rpow_le_rpow_of_exponent_le hx hat))
    (cut_mono (rpow_le_rpow_of_exponent_le hx htb))

theorem mem_log_band (hx : 1 < (X:ℝ)) {n : ℕ} (hn : n ∈ band X a b) :
    0 < n ∧ a < log (n:ℝ) / log (X:ℝ) ∧ log (n:ℝ)/log (X:ℝ) ≤ b := by
  have hp : 0 < (X:ℝ) := by linarith
  have hw := log_pos hx
  rw [band_eq_block, mem_block (by positivity) (by positivity)] at hn
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn.1
  have h₁ := log_lt_log (by positivity) hn.1
  have h₂ := log_le_log hn' hn.2
  rw [log_rpow hp] at h₁ h₂
  exact ⟨Nat.cast_pos.mp hn', (lt_div_iff₀ hw).mpr h₁, (div_le_iff₀ hw).mpr h₂⟩

theorem mem_log_band_iff (hx : 1 < (X:ℝ)) {n : ℕ} (hn : 0 < n) :
    n ∈ band X a b ↔ a < log (n:ℝ)/log (X:ℝ) ∧ log (n:ℝ)/log (X:ℝ) ≤ b := by
  have hp : 0 < (X:ℝ) := by linarith
  have hw := log_pos hx
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [band_eq_block, mem_block (by positivity) (by positivity),lt_div_iff₀ hw,div_le_iff₀ hw,
    ← log_rpow hp a,← log_rpow hp b,log_lt_log_iff (by positivity) hn',
    log_le_log_iff hn' (by positivity)]


theorem mertens_transfer {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → |(∑ i ∈ Icc 1 n, f i / i) - log (n:ℝ)| ≤ C)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |(∑ n ∈ band X a b, f n / log (X:ℝ) / n) - (b-a)| ≤ ε := by
  filter_upwards [prod_nat_log_atTop.eventually (eventually_ge_atTop ((2*C+2)/ε)),
    eventually_ge_atTop 2] with X h hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have hw := log_pos hx'
  have h₀ (t : ℝ) (ht : 0 ≤ t) :
      |(∑ n ∈ Icc 1 ⌊(X:ℝ)^t⌋₊, f n / n) - t*log (X:ℝ)| ≤ C+1 := by
    let m := ⌊(X:ℝ)^t⌋₊
    have hh : 1 ≤ m := Nat.le_floor (by simpa using one_le_rpow hx'.le ht)
    have hm : (1:ℝ) ≤ m := by exact_mod_cast hh
    have hm' : 0 < (m:ℝ) := by linarith
    have h₁ := log_le_log hm' (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^t))
    have h₂ := log_le_log (by positivity) (Nat.lt_floor_add_one ((X:ℝ)^t)).le
    rw [log_rpow hp] at h₁ h₂
    have h₃ := (log_increment hm').2.trans (inv_le_one_of_one_le₀ hm)
    rw [abs_le]
    obtain ⟨h₄,h₅⟩ := abs_le.mp (hf m hh)
    exact ⟨by linarith,by linarith⟩
  intro a b ha hab
  obtain ⟨hl,hu⟩ := abs_le.mp (h₀ a ha)
  obtain ⟨hl',hu'⟩ := abs_le.mp (h₀ b (ha.trans hab))
  have hs := band_prefix X a b (fun n => f n / n) hx'.le hab
  have hr := (div_le_iff₀ he).mp h
  simp_rw [div_right_comm (f _) (log (X:ℝ)), ← sum_div]
  rw [abs_le, le_sub_iff_add_le, le_div_iff₀ hw, sub_le_iff_le_add, div_le_iff₀ hw]
  constructor <;> linarith

theorem mertens_band {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |(∑ p ∈ band X a b with p.Prime, log (p:ℝ) / log (X:ℝ) / p) - (b-a)| ≤ ε := by
  obtain ⟨C,_,h⟩ := mertens
  let f (n : ℕ) := if n.Prime then log (n:ℝ) else 0
  have hf (n : ℕ) (hn : 1 ≤ n) : |(∑ i ∈ Icc 1 n, f i / i) - log (n:ℝ)| ≤ C := by
    simpa only [f, sum_filter,ite_div,zero_div] using h n hn
  simpa only [f, sum_filter,ite_div,zero_div] using mertens_transfer hf he

end Erdos470.Elementary
end
