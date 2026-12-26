module

public import Weird470.SmoothMass
public import Weird470.SmoothWaves
public import Weird470.SmallBilinear
public import Weird470.ProgressionEstimate

@[expose] public section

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


/-- Uniform estimates for the progression sums and the mean of the test. -/
theorem smooth_inputs (ht : TestPrimes) (he : 0 < e) (he' : e ≤ 0.001) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ H A B, SmoothingRange X H A B e →
      let F := rescale H (smooth X H A B)
      ‖total X F‖ ≤ η ∧ spread X ⌊(X:ℝ)^(0.38:ℝ)⌋₊ F ≤ η/log (X:ℝ) := by
  obtain ⟨U,hu⟩ := exists_nat_gt (max 1 (3/η))
  have hU : 1 ≤ U := by exact_mod_cast (le_max_left _ _).trans hu.le
  have hu' : 3/(U:ℝ) ≤ η := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hη).mp ((le_max_right _ _).trans hu.le)
  filter_upwards [smooth_waves ht he he' hU,progression_estimate hη,ev_grid] with X hw hp g
  intro H A B h
  have hh := h.span.upper.trans (rpow_le_rpow_of_exponent_le g.base.le
    (show (2:ℝ)/3-e/2 ≤ 2/3 by linarith))
  exact ⟨(h.total_bound g hU (hw H A B h)).trans hu',
    h.spread g (hp H A B h.scale h.span.lower hh h.start h.pos h.two h.three)⟩

/-- The average squared error is arbitrarily small for an appropriate
fixed band of exponents below 2/3. -/
theorem smooth_variance (ht : TestPrimes) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 0.001 ∧
      ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, onScale X H e →
        (∑ y ∈ centers X H,
          (fluct X H (width X H) (triangle (radius X H)) y)^2) ≤ ε * H := by
  let τ := ε/3
  have hp : 0 < τ := by unfold τ; positivity
  obtain ⟨δ,K,η,hδ,hδ',hK,hk,hη,ha⟩ := transfer (by norm_num : (1:ℝ)≤2000) hp
  have hh := ha 0.36 (by norm_num) (by norm_num)
  rw [show (0.36:ℝ)+0.02=0.38 by norm_num,show (1:ℝ)-0.36=0.64 by norm_num] at hh
  let E := τ/(K:ℝ)
  obtain ⟨e,U,he,he',hU,hb⟩ := small_bilinear hδ hδ' hK (by unfold E; positivity : 0 < E)
  refine ⟨e,he,he',?_⟩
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

theorem local_variance (ht : TestPrimes) : LocalVariance := by
  obtain ⟨e,he,he',hv⟩ := smooth_variance ht (by norm_num : (0:ℝ)<1/100000)
  refine ⟨e,he,he',?_⟩
  filter_upwards [hv] with X hv
  intro H h
  linarith only [hv H h]


end Transfer
end Erdos470.Elementary
end
