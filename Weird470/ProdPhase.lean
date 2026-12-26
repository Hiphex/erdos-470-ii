module

public import Weird470.ProdLocal

/-!
# A logarithmic phase for a quadratic test

A fixed additive twist supplies the rational linear term. The rephased
logarithm has a cubic error, which is small on intervals shorter than X^(2/3).
-/

@[expose] public section

open Finset Filter Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

def shortFreq (X : ℕ) (c β : ℝ) := (β-c)*X
def logPhase (X : ℕ) (c β : ℝ) (n : ℕ) :=
  phase (c*((n:ℝ)-X) + shortFreq X c β * log ((n:ℝ)/X))

def shortRotation (X : ℕ) (c β : ℝ) :=
  phase (-c*X - shortFreq X c β * log (X:ℝ))

def phaseCost (T c : ℝ) := 2 * π * (136*T + 128*|c|)

variable {X H u v n : ℕ} {e T c β : ℝ}

theorem phaseCost_nonneg (hT : 0 ≤ T) (c : ℝ) : 0 ≤ phaseCost T c := by
  unfold phaseCost
  positivity

private theorem local_phase_lipschitz (x y : ℝ) :
    ‖phase x - phase y‖ ≤ 2*π*|x-y| := by
  have hid : phase x - phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [hid, norm_mul, norm_phase, mul_one]
  exact norm_phase_sub_one_le _

theorem logPhase_eq (hX : 0 < X) (hn : 0 < n) (c β : ℝ) :
    logPhase X c β n =
      shortRotation X c β * (phase (c*n) * phase (shortFreq X c β * log (n:ℝ))) := by
  rw [logPhase, shortRotation, ← phase_add, ← phase_add,
    Real.log_div (by positivity) (by positivity)]
  congr 1
  ring

namespace ShortWindow

variable (h : ShortWindow X H u v e)
include h

private theorem phase_error_arg (hT : 0 ≤ T) (hβ : |β| ≤ T * H / X)
    (hn : n ∈ Ioc u v) (c : ℝ) :
    |c * ((n:ℝ)-X)^2 / (2*X) + β*((n:ℝ)-X) -
      (c*((n:ℝ)-X) + shortFreq X c β * log ((n:ℝ)/X))| ≤
      (136*T + 128*|c|) * ((H:ℝ)^3/(X:ℝ)^2) := by
  have hx := h.xpos
  have hh := h.hpos
  have hn' := Ioc_subset_Icc_self hn
  let z := ((n:ℝ)-X) / X
  have hz : 1 + z = (n:ℝ)/X := by unfold z; field_simp; ring
  let R := log ((n:ℝ)/X) - z + z^2/2
  have hR : |R| ≤ 2*(4*(H:ℝ)/X)^3 := by
    have h₁ := local_log2 (h.half_bound hn')
    rw [hz] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (h.normalized hn') _) (by norm_num))
  have hβ' : |β| ≤ T := by
    apply hβ.trans
    rw [div_le_iff₀ hx]
    exact mul_le_mul_of_nonneg_left (by linarith [h.small]) hT
  have hβc : |β-c| ≤ T+|c| := (abs_sub _ _).trans (add_le_add hβ' le_rfl)
  have hid :
      c * ((n:ℝ)-X)^2 / (2*X) + β*((n:ℝ)-X) -
      (c*((n:ℝ)-X) + shortFreq X c β * log ((n:ℝ)/X)) =
      β*((n:ℝ)-X)^2 / (2*X) - (β-c)*X*R := by
    unfold R z shortFreq
    field_simp
    ring
  rw [hid]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 2*(X:ℝ)),
    abs_mul, abs_mul, abs_of_pos hx]
  have h₁ := div_le_div_of_nonneg_right
    (mul_le_mul hβ (pow_le_pow_left₀ (abs_nonneg _) (h.endpoints hn') 2)
      (by positivity) (by positivity)) (show 0 ≤ 2*(X:ℝ) by positivity)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right hβc hx.le) hR
    (abs_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by field_simp; ring)

theorem phase_error (hT : 0 ≤ T) (hβ : |β| ≤ T * H / X)
    (hn : n ∈ Ioc u v) (c : ℝ) :
    ‖shortPhase X c β n - logPhase X c β n‖ ≤ phaseCost T c * (X:ℝ)^(-(3*e)) := by
  apply (local_phase_lipschitz _ _).trans
  rw [phaseCost, mul_assoc (2*π)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (h.phase_error_arg hT hβ hn c).trans (mul_le_mul_of_nonneg_left h.cubic (by positivity))

theorem weight_error (hn : n ∈ Ioc u v) :
    |1 - (X:ℝ)/n| ≤ 8*(X:ℝ)^(-(3*e)) := by
  have hx := h.xpos
  have hn' := h.point_pos (Ioc_subset_Icc_self hn)
  have hl := h.point_lower (Ioc_subset_Icc_self hn)
  rw [show 1 - (X:ℝ)/n = ((n:ℝ)-X)/n by
    rw [sub_div, div_self hn'.ne'], abs_div, abs_of_pos hn']
  apply le_trans _ (mul_le_mul_of_nonneg_left h.tiny (by norm_num : (0:ℝ) ≤ 8))
  rw [← mul_div_assoc, div_le_div_iff₀ hn' hx]
  exact (mul_le_mul_of_nonneg_right (h.endpoints (Ioc_subset_Icc_self hn)) hx.le).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hl h.hpos.le])

end ShortWindow

private theorem freq_lower {A : ℝ} (hx : 0 < (X:ℝ)) (hh : 0 < (H:ℝ))
    (h : A ≤ |β-c| * H) : A * windowY X H ≤ |shortFreq X c β| := by
  rw [shortFreq, abs_mul, abs_of_pos hx, windowY, ← mul_div_assoc, div_le_iff₀ hh]
  exact (mul_le_mul_of_nonneg_right h hx.le).trans_eq (by ring)

/-- The logarithmic frequency is large on the scale of the short window,
including when the rational quadratic coefficient vanishes. -/
theorem eventually_shortFreq {A : ℝ} (he : 0 < e) (hT : 0 ≤ T) (c : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, ∀ β : ℝ, ShortWindow X H u v e →
      |β| ≤ T * H / X → (c ≠ 0 ∨ A ≤ |β| * H) →
      A * windowY X H ≤ |shortFreq X c β| ∧ |shortFreq X c β| ≤ (X:ℝ)^2 / 2 := by
  have h₁ : ∀ᶠ X : ℕ in atTop, c ≠ 0 →
      T * (X:ℝ)^(-(3*e)) ≤ |c|/2 ∧ A ≤ |c|/2 * (X:ℝ)^(0.665:ℝ) := by
    by_cases hc : c = 0
    · exact Eventually.of_forall fun _ h => (h hc).elim
    have hpos : 0 < |c|/2 := half_pos (abs_pos.mpr hc)
    filter_upwards [(ProdSlow.const T).neg_power_bound (by positivity : 0 < 3*e) hpos,
      ((prod_nat_rpow_atTop (by norm_num : (0:ℝ) < 0.665)).const_mul_atTop hpos).eventually
        (eventually_ge_atTop A)] with X hh₁ hh₂
    exact fun _ => ⟨hh₁, hh₂⟩
  filter_upwards [h₁, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*(T+|c|)))] with X hc hx
  intro H u v β h hβ hcase
  have hx' := h.xpos
  constructor
  · apply freq_lower hx' h.hpos
    by_cases hz : c = 0
    · rw [hz,sub_zero]
      exact hcase.resolve_left (not_not.mpr hz)
    obtain ⟨hT₁,hA⟩ := hc hz
    have hβ' : |β| ≤ |c|/2 := by
      rw [mul_div_assoc] at hβ
      exact hβ.trans ((mul_le_mul_of_nonneg_left h.tiny hT).trans hT₁)
    have hgap : |c|/2 ≤ |β-c| := by
      have h₀ := abs_sub_abs_le_abs_sub c β
      rw [abs_sub_comm] at h₀
      linarith
    exact hA.trans (mul_le_mul hgap h.lower (by positivity) (abs_nonneg _))
  · rw [shortFreq, abs_mul, abs_of_pos hx']
    have hβ' : |β| ≤ T := by
      apply hβ.trans
      rw [div_le_iff₀ hx']
      exact mul_le_mul_of_nonneg_left (by linarith [h.small,h.hpos]) hT
    have hgap : |β-c| ≤ (X:ℝ)/2 := by linarith [abs_sub β c]
    exact (mul_le_mul_of_nonneg_right hgap hx'.le).trans_eq (by ring)

end Erdos470.Elementary.Transfer
end
