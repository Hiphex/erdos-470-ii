import Elementary470

/-!
# Variance with a prescribed exponent

This strengthens the existential choice of e in SmoothTest.
The first-crossing estimate only requires that e be small enough.
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}

open Erdos470.Smoothing PrimeReduction.Lattice

variable {A B U : ℕ}

namespace Cluster

open Erdos470.Elementary.Transfer.Small

theorem variable_bilinear :
  ∀ {δ ε : ℝ} {K : ℕ}, 0 < δ → δ ≤ 0.001 → (K:ℝ)*δ = 2 → 0 < ε →
  ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 0.001 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∃ T : ℕ, 1 ≤ T ∧
    ∀ᶠ X : ℕ in atTop, ∀ (H : ℕ) (g : ℕ → ℝ) (L : ℝ),
      onScale X H e → Window X (3*H) g 192 L → L ≤ 10^8*(H:ℝ)/X →
      RationalWaves X (3*H) T g →
      ∀ k < K, log (X:ℝ) *
        ‖multilinear ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.64:ℝ)⌋₊ (k+1) (rescale H g)‖ ≤ ε := by
  intro δ ε K hδ hδ' hnum hε
  have hK : 1 ≤ K := by
    by_contra! h
    simp [show K = 0 by omega] at hnum
  let e₀ := min 0.001 (ε / multiplier K δ)
  have hm := multiplier_pos hK δ
  refine ⟨e₀,by unfold e₀; positivity,min_le_left _ _,?_⟩
  intro e he he₀
  have he' : e ≤ 0.001 := he₀.trans (min_le_left _ _)
  have hc : multiplier K δ * e ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp (he₀.trans (min_le_right _ _))
  obtain ⟨C,hC,hmajor⟩ := hasMajorant hδ (by positivity : 0 < e/2000)
  let D := max C (10^8)
  have hcd : C ≤ D := le_max_left _ _
  have hd : 10^8 ≤ D := le_max_right _ _
  have hd' : 192 ≤ D := le_trans (by norm_num) hd
  obtain ⟨T,hT,hr⟩ := rough_estimate (hC.trans hcd) he
  refine ⟨T,hT,?_⟩
  filter_upwards [hmajor,ev_range he T,ev_bounds he he' hδ hδ' hK hnum]
    with X hmaj hrange hbounds
  intro H g L hH hwin hL hw k hk
  obtain ⟨c,hc',hdom⟩ := hmaj
  have hmaj' : Majorant ⌊(X:ℝ)^(e/2000)⌋₊ c D :=
    ⟨hc'.nonneg,hc'.mass,hc'.mean.trans hcd,hc'.fourth.trans hcd⟩
  have hwin' : Window X (3*H) g D L :=
    ⟨hwin.sep,hwin.nonneg.trans hd',hwin.diff_nonneg,hwin.support,
      fun n => (hwin.size n).trans hd',hwin.step⟩
  have hL' : L ≤ D*((3*H:ℕ):ℝ)/X := by
    apply hL.trans
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul hd (Nat.cast_le.mpr (by omega)) (by positivity)
      (zero_le_one.trans (hC.trans hcd))
  have hR := hrange H hH
  have hb := hr hR hmaj' hdom hwin' hL' hw
  exact ((hbounds H hH hR.sep).finite he hwin hb hk).trans hc

theorem band_variance {ε : ℝ} (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 0.001 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, onScale X H e →
        (∑ y ∈ centers X H,
          (fluct X H (width X H) (triangle (radius X H)) y)^2) ≤ ε * H := by
  have ht : TestPrimes := tests_of_periodic periodicRoughCancellation
  let τ := ε/3
  have hp : 0 < τ := by unfold τ; positivity
  obtain ⟨δ,K,η,hδ,hδ',hK,hk,hη,ha⟩ := transfer (by norm_num : (1:ℝ)≤2000) hp
  have hh := ha 0.36 (by norm_num) (by norm_num)
  rw [show (0.36:ℝ)+0.02=0.38 by norm_num,show (1:ℝ)-0.36=0.64 by norm_num] at hh
  let E := τ/(K:ℝ)
  obtain ⟨e₀,h₀,h₁,hsmall⟩ := variable_bilinear hδ hδ' hK (by unfold E; positivity : 0 < E)
  refine ⟨e₀,h₀,h₁,?_⟩
  intro e he he₀
  have he' := he₀.trans h₁
  obtain ⟨U,hU,hb⟩ := hsmall e he he₀
  filter_upwards [ev_grid,hh,hb,smooth_inputs ht he he' (lt_min hη hp),smooth_waves ht he he' hU]
    with X g hh hb hi hw
  intro H hs
  have h := smoothing_range g hs he he'
  let A := width X H
  let B := radius X H
  let F := rescale H (smooth X H A B)
  obtain ⟨hm,hl⟩ := hi H A B h
  have ha := hh F _ (h.envelope g) (hm.trans (min_le_left _ _))
    (hl.trans (div_le_div_of_nonneg_right (min_le_left _ _) (log_pos g.base).le))
  have hz := combined_bound g.base (hb H (smooth X H A B) _ hs h.window h.rate (hw H A B h))
  have hf : ‖against X F‖ ≤ τ+τ := by
    have hu : K*E = τ := mul_div_cancel₀ _ (by positivity : (K:ℝ) ≠ 0)
    exact (norm_le_norm_sub_add _ _).trans (add_le_add ha (hz.trans_eq hu))
  apply (div_le_iff₀ (g.width h.span)).mp
  rw [← h.energy g]
  exact (norm_sub_le _ _).trans ((add_le_add hf (hm.trans (min_le_right _ _))).trans_eq
    (by unfold τ; ring))

#print axioms band_variance

end Cluster

end Transfer
end Erdos470.Elementary
end
