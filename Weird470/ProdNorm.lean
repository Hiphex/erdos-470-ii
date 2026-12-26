module

public import Weird470.ProdNeutral

/-!
# The bounded linear frequencies

Summation by parts transfers a uniform bound for untwisted subintervals
to all linear phases of bounded variation. The remaining frequencies are
covered by TestOscillation.
-/

@[expose] public section

open Finset Real Filter PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

variable {X H u v : ℕ} {e A ε β : ℝ}

private theorem local_prefix (h : LocalRange X H u v e) {w : ℕ} (hw : w ∈ Icc u v) :
    LocalRange X H u w e :=
  ⟨h.lower,h.upper,h.left,(mem_Icc.mp hw).1,(mem_Icc.mp hw).2.trans h.right⟩

private theorem local_Ico (u v : ℕ) : Ico (u+1) (v+1) = Ioc u v := by
  ext n
  rw [mem_Ico,mem_Ioc]
  omega

private theorem linear_abel (h : ShortWindow X H u v e) (hε : 0 ≤ ε)
    (hprefix : ∀ w ∈ Icc u v, ‖∑ n ∈ Ioc u w, primeDiff X H n‖ ≤ ε)
    (hβ : |β| * H ≤ A) :
    ‖∑ n ∈ Ioc u v, primeDiff X H n * shortPhase X 0 β n‖ ≤ ε * (1 + 64*A) := by
  let T (n : ℕ) := 1 + 8*|β| * ((v:ℝ)+1 - n)
  have h₁ (j : ℕ) (hj : j ∈ Icc (u+1) (v+1)) :
      ‖∑ n ∈ Ico (u+1) j, primeDiff X H n‖ ≤ ε := by
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [local_Ico]
    exact hprefix w (mem_Icc.mpr ⟨by omega,by omega⟩)
  have h₂ : ‖shortPhase X 0 β (v+1)‖ ≤ T (v+1) := by
    simp [T,shortPhase]
  have h₃ (i : ℕ) (_ : i ∈ Ico (u+1) (v+1)) :
      ‖shortPhase X 0 β i - shortPhase X 0 β (i+1)‖ ≤ T i - T (i+1) := by
    simp only [shortPhase, zero_mul, zero_div, zero_add]
    apply (phase_lip _ _).trans_eq
    rw [show β * ((i:ℝ)-X) - β * (↑(i+1:ℕ)-X) = -β by push_cast; ring, abs_neg]
    unfold T
    push_cast
    ring
  have h₄ : T (u+1) ≤ 1 + 64*A := by
    unfold T
    push_cast
    linarith [mul_le_mul_of_nonneg_left h.width (abs_nonneg β)]
  rw [← local_Ico]
  exact (abel_bound (primeDiff X H) (shortPhase X 0 β) T (Nat.succ_le_succ h.order)
    hε h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_left h₄ hε)

theorem test_linear (hcomp : TestComparison) (he : 0 < e) (he' : e ≤ 0.001)
    (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, ∀ β : ℝ, LocalRange X H u v e → |β| * H ≤ A →
      ‖against X (short X H u v 0 β) - total X (short X H u v 0 β)‖ ≤ ε := by
  have hA' : 0 < 1 + 64*A := by linarith
  have heps := div_pos hε hA'
  filter_upwards [eventually_shortWindow he he',test_neutral hcomp he he' heps] with X hw hn
  intro H u v β h hβ
  have h₀ := hw H u v h
  have hpre (w : ℕ) (hw' : w ∈ Icc u v) : ‖∑ n ∈ Ioc u w, primeDiff X H n‖ ≤ ε/(1+64*A) := by
    have hr := local_prefix h hw'
    have h₁ := hn H u w hr
    rw [short_discrepancy (hw H u w hr)] at h₁
    simpa [shortPhase] using h₁
  rw [short_discrepancy h₀]
  exact (linear_abel h₀ heps.le hpre hβ).trans_eq (div_mul_cancel₀ _ hA'.ne')

/-- The full normalized estimate (15) for the sharp additive intervals. -/
theorem testPrimes (hcomp : TestComparison) (hosc : TestOscillation) : TestPrimes := by
  intro e T ε he he' hT hε p q hq
  obtain ⟨A,hA,hh⟩ := hosc he he' hT hε p q hq
  filter_upwards [hh,test_linear hcomp he he' hA hε] with X h₁ h₂
  intro H u v β hl hβ
  by_cases h : p ≠ 0 ∨ A ≤ |β| * H
  · exact h₁ H u v β hl hβ h
  have hp : p = 0 := by_contra fun hp => h (Or.inl hp)
  have hb : |β| * H ≤ A := (not_le.mp (fun hh => h (Or.inr hh))).le
  subst p
  simpa only [Int.cast_zero, zero_div] using h₂ H u v β hl hb

end Erdos470.Elementary.Transfer
end
