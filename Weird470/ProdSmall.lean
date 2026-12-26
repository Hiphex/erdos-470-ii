module

public import Weird470.ProdTransfer

/-!
# The small-factor comparison and oscillation estimates

The analytic hypotheses are isolated in AllProdLarge. The ordinary
exponential sum kernel used for smaller values is supplied by HKernel.
-/

@[expose] public section

open Finset Filter Real
noncomputable section
namespace Erdos470.Elementary.Transfer

private theorem index_size {k K : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hK : (K:ℝ)*δ = 2) (hk : k < K) : ((k+1:ℕ):ℝ)*δ ≤ 2 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_iff.mpr hk)) hδ.le).trans_eq hK

private theorem compare_triangle {P Q R S : ℂ} {ε : ℝ}
    (h₁ : ‖P-Q‖ ≤ ε/3) (h₂ : ‖R-S‖ ≤ ε/3) (h₃ : ‖Q-S‖ ≤ ε/3) :
    ‖P-R‖ ≤ ε := by
  have h : P-R = (P-Q) - (R-S) + (Q-S) := by ring
  rw [h]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

theorem smallComparison (hLarge : AllProdLarge) : SmallComparison := by
  intro δ e B ε K k hδ hδ' hK hk he he' hB hε
  have hε' : 0 < ε/3 := by positivity
  have hB' : 0 < B := by linarith
  have hgood := goodWindows_ideal hLarge (Nat.succ_pos k)
    (index_size hδ hK hk) hδ hδ' (by decide : 0 < 1) (Twist.one 1)
  have hcmp := hgood.2 8 B _ (by norm_num) hB' hε'
  filter_upwards [eventually_shortWindow he he', hcmp,
    smallTuple_short_error hδ (k+1) he (by norm_num : (0:ℝ) ≤ 0) 0 hε',
    smallTuple_broad_error hδ (k+1) he hB hε'] with X hw hA hs hb
  intro H u v hl
  have h := hw H u v hl
  have h₁ := hs H u v 0 h (by simp)
  have h₂ := hb H u v h
  have h₃ := hA _ _ _ h.ylo h.yhi h.logEnd_left h.logEnd_le h.logEnd_right
  rw [← idealShort_zero, idealBroad_eq h.xposNat] at h₃
  rw [← norm_smallTuple h.xposNat]
  unfold compareTest
  rw [smallTuple_sub_mul]
  exact compare_triangle h₁ h₂ h₃

theorem smallOscillation (hLarge : AllProdLarge) : SmallOscillation := by
  intro δ e T ε K k hδ hδ' hK hk he he' hT hε p q hq
  have hT' : 0 ≤ T := by linarith
  have hq' : 0 < q := hq
  have hgood := goodWindows_ideal hLarge (Nat.succ_pos k) (index_size hδ hK hk)
    hδ hδ' hq' (rationalTwist_twist p hq')
  obtain ⟨A,hA,hosc⟩ := hgood.1 8 _ (by norm_num) (half_pos hε)
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  filter_upwards [eventually_shortWindow he he', hosc,
    eventually_shortFreq (A:=A) he hT' ((p:ℝ)/q),
    smallTuple_short_error hδ (k+1) he hT' ((p:ℝ)/q) (half_pos hε)] with X hw hA' hf hs
  intro H u v β hl hβ hcase
  have h := hw H u v hl
  have hcase' : (p:ℝ)/q ≠ 0 ∨ A ≤ |β| * H := by
    rcases hcase with hp|hp
    · exact Or.inl (div_ne_zero (Int.cast_ne_zero.mpr hp) (by positivity))
    · exact Or.inr ((le_max_right 1 A).trans hp)
  have ⟨hf₁,hf₂⟩ := hf H u v β h hβ hcase'
  have h₁ := hs H u v β h hβ
  have h₂ := hA' _ _ _ _ h.ylo h.yhi h.logEnd_left h.logEnd_le h.logEnd_right hf₁ hf₂
  rw [← norm_smallTuple h.xposNat]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ ?_).trans_eq (add_halves ε))
  rw [idealShort_norm]
  exact h₂

end Erdos470.Elementary.Transfer
end
