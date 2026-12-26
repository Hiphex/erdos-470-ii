module

public import Weird470.ProdPrimeNorm

/-!
# The untwisted short-interval normalization
-/

@[expose] public section

open Finset Real Filter PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

variable {X H u v : ℕ} {e B C ε : ℝ}

private theorem norm_support (h : ShortWindow X H u v e) : Ioc u v ⊆ sample X := by
  intro n hn
  have hn' := mem_Ioc.mp hn
  have hX := h.xlarge
  have hh : 8 * H ≤ X := by exact_mod_cast h.small
  have hr := h.right
  have hsq : 2 * X ≤ X^2 := by nlinarith
  exact mem_Ioc.mpr ⟨by omega,by omega⟩

private theorem sum_short_support (h : ShortWindow X H u v e) (c β : ℝ) (w : ℕ → ℂ) :
    (∑ n ∈ sample X, w n * short X H u v c β n) =
      ∑ n ∈ Ioc u v, w n * (shortPhase X c β n / H) := by
  rw [← sum_subset (norm_support h) (fun n _ hn => by rw [short, ite_eq_right hn, mul_zero])]
  exact sum_congr rfl fun _ hn => by rw [short, ite_eq_left hn]

theorem short_total_zero (h : ShortWindow X H u v e) :
    total X (short X H u v 0 0) = ((((v:ℝ)-u)/H:ℝ):ℂ) := by
  have hs := sum_short_support h 0 0 (fun _ => 1)
  simp only [one_mul,shortPhase,zero_mul,zero_div,add_zero,phase_zero,
    sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub h.order] at hs
  rw [total,hs]
  push_cast
  ring

def primeDiff (X H n : ℕ) : ℂ :=
  ((if n.Prime then (log (X:ℝ):ℂ) else 0) - 1) / H

theorem short_discrepancy (h : ShortWindow X H u v e) (c β : ℝ) :
    against X (short X H u v c β) - total X (short X H u v c β) =
      ∑ n ∈ Ioc u v, primeDiff X H n * shortPhase X c β n := by
  let w (n : ℕ) := (if n.Prime then (log (X:ℝ):ℂ) else 0) - 1
  trans ∑ n ∈ sample X, w n * short X H u v c β n
  · rw [against,total,sum_filter,Finset.mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    unfold w
    split <;> ring
  · rw [sum_short_support h]
    exact sum_congr rfl fun _ _ => by unfold w primeDiff; ring

private theorem against_comparison (X H u v : ℕ) (B : ℝ) :
    against X (compareTest X H u v B) =
      against X (short X H u v 0 0) -
      ((((v:ℝ)-u)/(H*B):ℝ):ℂ) * against X (broad X B) := by
  simp only [against,compareTest,sum_sub_distrib,← Finset.mul_sum]
  ring

private theorem norm_untwisted (h : ShortWindow X H u v e) (hB : 1 ≤ B)
    (h₁ : ‖against X (broad X B) - (B:ℂ)‖ ≤ C)
    (h₂ : ‖against X (compareTest X H u v B)‖ ≤ ε/2)
    (h₃ : 8 / B * C ≤ ε/2) :
    ‖against X (short X H u v 0 0) - total X (short X H u v 0 0)‖ ≤ ε := by
  have hB' : 0 < B := by linarith
  have hh := h.hpos
  let w := ((v:ℝ)-u)/(H*B)
  have hw : ‖(w:ℂ)‖ ≤ 8/B := by
    have hv : (u:ℝ) ≤ v := by exact_mod_cast h.order
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ w by
      unfold w; exact div_nonneg (sub_nonneg.mpr hv) (by positivity))]
    unfold w
    rw [div_le_div_iff₀ (by positivity) hB']
    exact (mul_le_mul_of_nonneg_right h.width hB'.le).trans_eq (by ring)
  have hw' : (w:ℂ) * (B:ℂ) = ((((v:ℝ)-u)/H:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    unfold w
    field_simp
  have hid : against X (short X H u v 0 0) - total X (short X H u v 0 0) =
      against X (compareTest X H u v B) + (w:ℂ) * (against X (broad X B) - (B:ℂ)) := by
    rw [short_total_zero h,against_comparison,mul_sub (w:ℂ),hw']
    unfold w
    ring
  rw [hid]
  apply (norm_add_le _ _).trans
  apply le_trans _ (add_halves ε).le
  apply add_le_add h₂
  rw [norm_mul]
  exact (mul_le_mul hw h₁ (norm_nonneg _) (by positivity)).trans h₃

theorem test_neutral (hcomp : TestComparison) (he : 0 < e) (he' : e ≤ 0.001)
    (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, LocalRange X H u v e →
      ‖against X (short X H u v 0 0) - total X (short X H u v 0 0)‖ ≤ ε := by
  obtain ⟨C,hC,hb⟩ := broad_prime_error
  let B := 1+16*C/ε
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB' : 0 < B := by linarith
  have h₃ : 8 / B * C ≤ ε/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB']
    unfold B
    field_simp
    linarith
  filter_upwards [eventually_shortWindow he he',hb B hB,hcomp he he' hB (half_pos hε)]
    with X hw h₁ h₂
  intro H u v hl
  exact norm_untwisted (hw H u v hl) hB h₁ (h₂ H u v hl) h₃

end Erdos470.Elementary.Transfer
end
