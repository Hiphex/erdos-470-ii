import ShortBroad

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}


theorem short_reduction (hc : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (K : ℕ) (η E : ℝ), 0 < δ ∧ δ ≤ 0.001 ∧ (K:ℝ)*δ = 2 ∧
    1 ≤ K ∧ 0 < η ∧ 0 < E ∧
    ∀ᶠ X : ℕ in atTop, ∀ (F : ℕ → ℂ) (G : ℕ → ℝ),
      Envelope X C F G → ‖total X F‖ ≤ η →
      spread X (upto X) F ≤ η/log (X:ℝ) →
      (∀ k < K, smallFactors X δ k F ≤ E) → ‖against X F‖ ≤ ε := by
  obtain ⟨δ,K,η,hδ,hδ',hK,hk,hη,ht⟩ := transfer hc (half_pos hε)
  let E := (ε/2)/(K:ℝ)
  refine ⟨δ,K,η,E,hδ,hδ',hK,hk,hη,by unfold E; positivity,?_⟩
  have he := ht 0.6 (by norm_num) le_rfl
  rw [show (0.6:ℝ)+0.02=0.62 by norm_num,show (1:ℝ)-0.6=0.4 by norm_num] at he
  filter_upwards [he,ev_pow_one] with X h hx
  intro F G hf hm hs hb
  have ha := h F G hf hm hs
  have hh := combined_bound (z:=⌊(X:ℝ)^δ⌋₊) (M:=⌊(X:ℝ)^(0.4:ℝ)⌋₊) (F:=F)
    (E:=E) (K:=K) hx hb
  have hy : K*E = ε/2 := mul_div_cancel₀ _ (by positivity : (K:ℝ) ≠ 0)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ha hh).trans_eq (by rw [hy,add_halves]))

theorem comparison_of_small (hsmall : SmallComparison) : TestComparison := by
  intro e b ε he he' hb hε
  have hc : 1 ≤ 8+8*exp b := by linarith only [exp_pos b]
  obtain ⟨δ,K,η,E,hδ,hδ',hK,_,hη,hE,ht⟩ := short_reduction hc hε
  have hh : ∀ᶠ X : ℕ in atTop, ∀ k ∈ range K, ∀ H u v : ℕ, LocalRange X H u v e →
      smallFactors X δ k (compareTest X H u v b) ≤ E :=
    (eventually_all_finset _).mpr (fun k hk => hsmall hδ hδ' hK (mem_range.mp hk) he he' hb hE)
  filter_upwards [ht,hh,comparison_inputs he hb hη] with X ht hh hi
  intro H u v h
  obtain ⟨G,hg,hm,hs⟩ := hi H u v h
  exact ht _ G hg hm hs (fun k hk => hh k (mem_range.mpr hk) H u v h)

theorem oscillation_of_small (hsmall : SmallOscillation) : TestOscillation := by
  intro e T ε he he' hT hε p q hq
  obtain ⟨δ,K,η,E,hδ,hδ',hK,hk,hη,hE,ht⟩ :=
    short_reduction (by norm_num : (1:ℝ)≤8) (half_pos hε)
  let c := (p:ℝ)/q
  let I := @Finset.univ (Fin K) _
  have hi : I.Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have hh (k : Fin K) : ∃ A : ℝ, 1 ≤ A ∧
      ∀ᶠ X : ℕ in atTop, ∀ (H u v : ℕ) (β : ℝ), LocalRange X H u v e →
        |β| ≤ T * H / X → (p ≠ 0 ∨ A ≤ |β| * H) →
        smallFactors X δ k.val (short X H u v c β) ≤ E :=
    hsmall hδ hδ' hK k.isLt he he' hT hE p q hq
  choose A hA ha using hh
  obtain ⟨B,hB,hb⟩ := oscillatory c T he (lt_min hη (half_pos hε))
  let U := max B (I.sup' hi A)
  refine ⟨U,hB.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,hb,Filter.eventually_all.mpr ha,ev_grid] with X ht hb ha g
  intro H u v β h hβ hU
  have hc : c ≠ 0 ∨ B ≤ |β| * H :=
    hU.imp (fun hp => div_ne_zero (by exact_mod_cast hp) (by positivity))
      (fun hu => (le_max_left _ _).trans hu)
  obtain ⟨hm,hs⟩ := hb H u v β h hβ hc
  have h₁ := g.short_envelope h he.le c β
  have h₂ := ht _ _ h₁ (hm.trans (min_le_left _ _)) (hs.trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (log_pos g.base).le))
  have ht' : ‖against X (short X H u v c β)‖ ≤ ε/2 := by
    apply h₂
    intro k hkk
    apply ha ⟨k,hkk⟩ H u v β h hβ
    have hu : A ⟨k,hkk⟩ ≤ U := (le_sup' A (mem_univ _)).trans (le_max_right _ _)
    exact hU.imp id (fun h' => hu.trans h')
  exact (norm_sub_le _ _).trans ((add_le_add ht' (hm.trans (min_le_right _ _))).trans_eq
    (add_halves _))

#print axioms comparison_of_small
#print axioms oscillation_of_small

end Transfer
end Erdos470.Elementary
end
