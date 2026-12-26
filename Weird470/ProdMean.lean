module

public import Weird470.ProdCombine

/-!
# The sampled product mean theorem

This is the finite form of (13). The only analytic inputs are the
one-factor large-value estimate and the ordinary exponential sum kernel.
-/

@[expose] public section

open Filter Finset Real
noncomputable section
namespace Erdos470.Elementary

variable {k : ℕ} {δ : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

private def prodAbs (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ)
    (θ : ℝ) (i : Fin k) (j : ℤ) :=
  ‖gridPoly X δ (a i) (b i) (ξ i) θ j‖

private theorem prod_common_large (hk : 0 < k)
    (hlarge : ∀ i, HasProdLarge δ (a i) (b i) (ξ i)) :
    ∃ κ B : ℝ, 0 < κ ∧ 1 ≤ B ∧
      (∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 → ∀ i : Fin k,
        (∑ j ∈ prodGrid X δ with (X:ℝ)^(-κ) ≤ prodAbs X δ a b ξ θ i j,
          prodAbs X δ a b ξ θ i j ^ 3) ≤ B) ∧
      (∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
        ∀ i : Fin k, (∑ j ∈ (prodGrid X δ).filter (fun j => t ≤ |gridArg X δ θ j|)
          with (X:ℝ)^(-κ) ≤ prodAbs X δ a b ξ θ i j, prodAbs X δ a b ξ θ i j ^ 3) ≤ ε) := by
  unfold HasProdLarge at hlarge
  choose κ C hκ hC hbig hoff using hlarge
  obtain ⟨i₀, _, hmin⟩ := univ.exists_min_image κ ⟨⟨0,hk⟩, mem_univ _⟩
  obtain ⟨i₁, _, hmax⟩ := univ.exists_max_image C ⟨⟨0,hk⟩, mem_univ _⟩
  have hthreshold {X : ℕ} (hX : 1 ≤ X) (i : Fin k) :
      (X:ℝ)^(-(κ i)) ≤ (X:ℝ)^(-(κ i₀)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (neg_le_neg (hmin _ (mem_univ i)))
  refine ⟨κ i₀, C i₁ + 1, hκ i₀, by linarith [hC i₁], ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, eventually_all.mpr hbig] with X hX h
    intro θ hθ i
    apply le_trans _ ((h i θ hθ).trans ((hmax i (mem_univ _)).trans (by linarith)))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (norm_nonneg _) _)
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,(hthreshold hX i).trans hj'⟩
  · intro t ε ht he
    filter_upwards [eventually_ge_atTop 1, eventually_all.mpr (fun i => hoff i t ε ht he)]
      with X hX h
    intro θ hθ i
    apply le_trans _ (h i θ hθ)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (norm_nonneg _) _)
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hj,hjt⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,(hthreshold hX i).trans hj',hjt⟩

private theorem prod_small_cost (hk : 0 < k) (hδ : 0 < δ)
    {B κ : ℝ} (hB : 1 ≤ B) (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ((X:ℝ)^r)^k * (B^k * (X:ℝ)^(-κ))^(0.001:ℝ) *
      ((k:ℝ) * (1 + log ((prodGrid X δ).card:ℝ))) ≤ ε := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hB' : 0 ≤ B := by linarith
  let r := κ * 0.0005 / k
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, ?_⟩
  intro ε he
  have hs : ProdSlow (fun X => (B^k)^(0.001:ℝ) *
      ((k:ℝ) * (1 + log ((prodGrid X δ).card:ℝ)))) :=
    (ProdSlow.const _).mul ((ProdSlow.const _).mul
      ((ProdSlow.const _).add (ProdSlow.grid_log hδ)))
  filter_upwards [eventually_ge_atTop 1,
    hs.neg_power_bound (show 0 < κ * 0.0005 by positivity) he] with X hX h
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hexp : -(κ * 0.0005) = r*k + -κ * 0.001 := by
    unfold r
    rw [div_mul_cancel₀ _ hk'.ne']
    ring
  rw [hexp, Real.rpow_add hx, Real.rpow_mul_natCast hx.le,
    Real.rpow_mul hx.le (-κ)] at h
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact le_trans (le_of_eq (by ring)) h

/-- The finite-grid product estimate, including its off-zero form. -/
theorem hasProdMean (hk : 3 ≤ k) (hδ : 0 < δ)
    (ha : ∀ i, δ ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ 0.4)
    (hA : 0.998 ≤ ∑ i, a i) (hξ : ∀ i n, ‖ξ i n‖ ≤ 1)
    (hKer : ∀ B c : ℝ, 0.2 ≤ B → B ≤ 0.4 → B ≤ c → HasProdKernel B c)
    (hLarge : ∀ i, HasProdLarge δ (a i) (b i) (ξ i)) : HasProdMean δ a b ξ := by
  have hk' : 0 < k := by omega
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk'
  have ha₀ (i) : 0 ≤ a i := hδ.le.trans (ha i)
  obtain ⟨κ,B,hκ,hB,hbig,hoff⟩ := prod_common_large hk' hLarge
  have hB₀ : 0 < B := by linarith
  obtain ⟨r,hr,hcost⟩ := prod_small_cost hk' hδ hB hκ
  have hweak := eventually_all.mpr (fun i =>
    gridPoly_rank hδ (ha i) (hab i) (hb i) (hξ i) hKer hr)
  have haux (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, |θ| ≤ (X:ℝ)^2 / 2 →
        ∀ E ⊆ prodGrid X δ, ∀ U : ℝ,
        (∀ i, (∑ j ∈ E with (X:ℝ)^(-κ) ≤ prodAbs X δ a b ξ θ i j,
          prodAbs X δ a b ξ θ i j ^ 3) ≤ U) →
        (∑ j ∈ E, ∏ i, prodAbs X δ a b ξ θ i j) ≤ B^k * (k*U) + ε := by
    filter_upwards [eventually_ge_atTop 1, hweak, hbig, hcost ε he] with X hX hw hB' hc
    intro θ hθ E hE U hU
    have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
    have ht : (X:ℝ)^(-κ) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hx (neg_nonpos.mpr hκ.le)).trans_eq
        (Real.rpow_zero _)
    exact (prod_combined_bound hk hB (Real.one_le_rpow hx hr.le) (by positivity) ht
      (f:=prodAbs X δ a b ξ θ) (fun _ _ => norm_nonneg _) ha₀ hA
      (fun i => hw i θ) (hB' θ hθ) hE hU).trans (add_le_add le_rfl hc)
  constructor
  · refine ⟨B^k * (k*B) + 1, by positivity, ?_⟩
    filter_upwards [haux 1 one_pos, hbig] with X h hB'
    intro θ hθ
    exact h θ hθ _ (Subset.refl _) B (hB' θ hθ)
  · intro t ε ht he
    let U := ε/2 / (B^k*k)
    have hU : 0 < U := by unfold U; positivity
    filter_upwards [haux (ε/2) (half_pos he), hoff t U ht hU] with X h h'
    intro θ hθ
    apply (h θ hθ _ (filter_subset _ _) U (h' θ hθ)).trans_eq
    unfold U
    field_simp
    ring

end Erdos470.Elementary
end
