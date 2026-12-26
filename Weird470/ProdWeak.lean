module

public import Weird470.ProdExponents
public import Weird470.ProdSlow

/-!
# A weak bound for a single sampled polynomial

Raising to the least power with lower exponent at least 1/5 ensures the
kernel estimate applies while retaining enough separation on the grid.
-/

@[expose] public section

open Real Finset Filter
noncomputable section
namespace Erdos470.Elementary

variable {X m : ℕ} {δ a b c M C : ℝ} {ξ : ℕ → ℂ}

theorem prod_choose_power (ha : 0 < a) (ha' : a ≤ 0.4) :
    ∃ m : ℕ, 0 < m ∧ 0.2 ≤ (m:ℝ)*a ∧ (m:ℝ)*a ≤ 0.4 := by
  let m := ⌈(0.2:ℝ)/a⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  refine ⟨m, hm, (div_le_iff₀ ha).mp (Nat.le_ceil _), ?_⟩
  rcases le_total 0.2 a with h | h
  · have h₁ : m ≤ 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_one, div_le_iff₀ ha, one_mul]
      exact h)
    have h₂ : m = 1 := by omega
    simpa [h₂] using ha'
  · have h₁ : (m:ℝ) < 0.2/a + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ := mul_lt_mul_of_pos_right h₁ ha
    rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at h₂
    linarith

private theorem prod_power_grid_bound (hX : 1 ≤ (X:ℝ)) (hδ : 0 < δ)
    (ha : δ ≤ a) (hb' : b ≤ 0.4) (hm : 0 < m) (hma : (m:ℝ)*a ≤ 0.4) :
    (m:ℝ)*b * log (X:ℝ) ≤ gridScale X δ / 2 := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : (m:ℝ)*δ ≤ 0.4 := (mul_le_mul_of_nonneg_left ha hm₀.le).trans hma
  have hc : (m:ℝ)*b ≤ (10 / δ) / 2 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left hb' (mul_nonneg hm₀.le hδ.le)]
  exact (mul_le_mul_of_nonneg_right hc (Real.log_nonneg hX)).trans_eq
    (by unfold gridScale; ring)

private def weakCost (X : ℕ) (δ c M C : ℝ) : ℝ :=
  1 + 2 * M^2 * gridScale X δ * (1 + c * log (X:ℝ))^2 + prodLevelCost X δ c M C

private theorem weakCost_slow (hδ : 0 < δ) (c M C : ℝ) :
    ProdSlow (fun X => 2 * weakCost X δ c M C) := by
  open ProdSlow in
  exact (const 2).mul (((const 1).add (((const (2*M^2)).mul (scale δ)).mul
    (((const 1).add ((const c).mul logarithm)).pow 2))).add (levelCost hδ c M C))

private theorem prod_level_rank (hX : 1 ≤ (X:ℝ)) (hQ : 1 ≤ gridScale X δ)
    (hc : c * log (X:ℝ) ≤ gridScale X δ / 2) (hc' : 0 ≤ c)
    (hM : 0 < M) (hC : 0 < C) (hm : 0 < m) (hb : 0.2 ≤ (m:ℝ)*a) (hb' : (m:ℝ)*a ≤ 0.4)
    (hKer : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖prodKernel X (m*a) c v‖ ≤ C * (log (X:ℝ)/(1 + |v|) + √|v| / (X:ℝ)^(m*a)))
    {α : ℕ → ℂ} (hα : ∀ n ∈ band X (m*a) c, ‖α n‖ ≤ M * (n:ℝ)⁻¹)
    {θ : ℝ} (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (heq : ∀ j, f j ^ m = ‖samplePoly X δ (m*a) c α θ j‖)
    {j : ℤ} (hj : j ∈ prodGrid X δ) :
    (levelCount (prodGrid X δ) f j : ℝ) ^ ((1.01:ℝ) * a) * f j ≤
      2 * weakCost X δ c M C := by
  have hQ₀ : 0 < gridScale X δ := by linarith
  have hW := Real.log_nonneg hX
  have hR := prodRow_pos hQ₀
  have hD : 0 < prodCost X c M C := by unfold prodCost; positivity
  have hL : 0 ≤ prodLevelCost X δ c M C := by unfold prodLevelCost; positivity
  have hF : 0 ≤ 2 * M^2 * gridScale X δ * (1 + c * log (X:ℝ))^2 := by positivity
  have hp : 1 ≤ weakCost X δ c M C := by unfold weakCost; linarith
  rcases (hf j).eq_or_lt with hz|hz
  · rw [← hz, mul_zero]
    linarith
  let E := (prodGrid X δ).filter fun i => f j ≤ f i
  have hE : E ⊆ prodGrid X δ := filter_subset _ _
  have hV : 0 < f j ^ m := by positivity
  have hv i (hi : i ∈ E) : f j ^ m ≤ ‖samplePoly X δ (m*a) c α θ i‖ := by
    rw [← heq]
    exact pow_le_pow_left₀ hz.le (mem_filter.mp hi).2 _
  apply prod_rank_le hm hX (levelCount_ge_one _ _ hj) hb hb' hp
  · exact (prod_level_first hX hQ hc hc' hM.le hα hE hV.le hv).trans
      (mul_le_mul_of_nonneg_right (by unfold weakCost; linarith) (by positivity))
  · exact (prod_level_second hX hQ₀ hc' hM hC hKer hα hE hV hv).trans
      (mul_le_mul_of_nonneg_right (by unfold weakCost; linarith) (by positivity))

/-- A uniform weak-type estimate at every rank, including ties and zeros. -/
theorem gridPoly_rank (hδ : 0 < δ) (ha : δ ≤ a) (hab : a < b) (hb : b ≤ 0.4)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (hKernel : ∀ B c : ℝ, 0.2 ≤ B → B ≤ 0.4 → B ≤ c → HasProdKernel B c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ, ∀ j ∈ prodGrid X δ,
      (levelCount (prodGrid X δ) (fun i => ‖gridPoly X δ a b ξ θ i‖) j : ℝ) ^
      ((1.01:ℝ)*a) * ‖gridPoly X δ a b ξ θ j‖ ≤ (X:ℝ)^ε := by
  obtain ⟨m,hm,hm₁,hm₂⟩ := prod_choose_power (hδ.trans_le ha) (hab.le.trans hb)
  have hmc : (m:ℝ)*a ≤ m*b := mul_le_mul_of_nonneg_left hab.le (by positivity)
  obtain ⟨C,hC,hKer⟩ := hKernel _ _ hm₁ hm₂ hmc
  let A : Fin m → ℝ := fun _ => a
  let B : Fin m → ℝ := fun _ => b
  let χ : Fin m → ℕ → ℂ := fun _ => ξ
  obtain ⟨M,hM,hα⟩ := boxCoeff_bound hδ A B (ξ:=χ) (fun _ => hξ)
  have hM' : 0 < M := by linarith
  have hc' : 0 ≤ (m:ℝ)*b := by linarith
  filter_upwards [eventually_ge_atTop 2, hKer, (weakCost_slow hδ (m*b) M C).bound he,
    (prod_scale_atTop hδ).eventually (eventually_ge_atTop 1)] with X hX hKer' hcost hQ
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx' : 0 < X := by omega
  let α (n : ℕ) := boxCoeff X δ A B χ n / n
  have hα' (n : ℕ) (hn : n ∈ band X (m*a) (m*b)) : ‖α n‖ ≤ M * (n:ℝ)⁻¹ := by
    have h₁ : ‖boxCoeff X δ A B χ n‖ ≤ M := hα X hX n (by simpa [A,B] using hn)
    unfold α
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  intro θ j hj
  have heq (i : ℤ) : ‖gridPoly X δ a b ξ θ i‖ ^ m =
      ‖samplePoly X δ (m*a) (m*b) α θ i‖ := by
    rw [gridPoly, ← norm_pow, harmonic_pow_eq m hm hx']
    rfl
  exact (prod_level_rank hx hQ (prod_power_grid_bound hx hδ ha hb hm hm₂) hc' hM' hC
    hm hm₁ hm₂ hKer' hα' _ (fun _ => norm_nonneg _) heq hj).trans hcost

end Erdos470.Elementary
end
