module

public import Weird470.SmoothTarget

/-!
# Reciprocal mass in a short logarithmic range

An elementary partial summation inequality retains the difference
of the two endpoint logarithms. The upper sieve bounds every partial
sum in the required range.
-/

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}


lemma log_step {x : ℝ} (hx : 0 < x) : 1/(x+1) ≤ log (x+1) - log x := by
  have hl := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div hx.ne' (by positivity)] at hl
  have he : x/(x+1) - 1 = -(1/(x+1)) := by field_simp; ring
  linarith

lemma partial_recip {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (ha : 1 ≤ A) (hab : A ≤ U)
    (hs : ∀ m : ℕ, A ≤ m → (∑ n ∈ Ioc A m, f n) ≤ C*m) :
    (∑ n ∈ Ioc A U, f n/n) ≤ C*(1 + log (U:ℝ) - log A) := by
  have aux (b : ℕ) (hb : A ≤ b) :
      (∑ n ∈ Ioc A b, f n/n) - (∑ n ∈ Ioc A b, f n)/b ≤ C*(log (b:ℝ)-log A) := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hb
      have ht : (∑ n ∈ Ioc A b, f n)/b - (∑ n ∈ Ioc A b, f n)/((b:ℝ)+1) ≤
          C*(log ((b:ℝ)+1)-log b) := by
        calc
          _ = (∑ n ∈ Ioc A b, f n)/b * (1/((b:ℝ)+1)) := by field_simp; ring
          _ ≤ C*(1/((b:ℝ)+1)) := mul_le_mul_of_nonneg_right
            ((div_le_iff₀ hp).mpr (hs b hb)) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (log_step hp) hc
      rw [sum_Ioc_succ_top hb,sum_Ioc_succ_top hb,Nat.cast_add,Nat.cast_one,add_div]
      linarith only [ht,ih]
  have hu : 0 < (U:ℝ) := by exact_mod_cast ha.trans hab
  have ht := (div_le_iff₀ hu).mpr (hs U hab)
  linarith only [ht,aux U hab]

lemma rho_recip (hX : 2 ≤ X) (hδ : 0 < δ) (ha : (X:ℝ)^(4*δ) ≤ A)
    (hab : A ≤ U) :
    (∑ n ∈ Ioc A U, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤
      (4/(δ*log (X:ℝ))) * (1 + log (U:ℝ) - log A) := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hw := log_pos hx
  have ha' : 1 ≤ A := by
    have ht := (one_le_rpow hx.le (show 0 ≤ 4*δ by positivity)).trans ha
    exact_mod_cast ht
  refine partial_recip (by positivity) ha' hab ?_
  intro m hm
  have ht := rho_at_scale 0 hX hδ le_rfl (ha.trans (Nat.cast_le.mpr hm))
  rw [zero_add] at ht
  apply le_trans _ (ht.trans_eq (by ring))
  exact sum_le_sum_of_subset_of_nonneg
    (fun n hn => mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩)
    (fun _ _ _ => rho_nonneg _ _)

theorem short_recip (hX : 2 ≤ X) (hδ : 0 < δ) (ha : (X:ℝ)^(4*δ) ≤ A)
    (hab : A ≤ U) (hlo : (X:ℝ)^(1/3-6*e) ≤ A)
    (hhi : (U:ℝ) ≤ (X:ℝ)^(1/3+2*e)) (he : 1 ≤ e*log (X:ℝ)) :
    (∑ n ∈ Ioc A U, rho ⌊(X:ℝ)^δ⌋₊ n / n) ≤ 36*e/δ := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hw := log_pos hx
  have hU : 0 < (U:ℝ) := lt_of_lt_of_le (by positivity) (ha.trans (Nat.cast_le.mpr hab))
  have h₁ := log_le_log (by positivity) hlo
  have h₂ := log_le_log hU hhi
  rw [log_rpow (by positivity)] at h₁ h₂
  calc
    _ ≤ _ := rho_recip hX hδ ha hab
    _ ≤ (4/(δ*log (X:ℝ))) * (9*e*log (X:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [h₁,h₂,he]
    _ = _ := by field_simp; ring


end Small
end Erdos470.Elementary.Transfer
end
