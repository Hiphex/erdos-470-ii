module

public import Weird470.HUpper
public import Weird470.HRank
public import Weird470.ProdMoment

/-!
# Cubic moments on the large values

Apply the weighted Gram inequality to the upper polynomial. On a subset of
the grid only its cardinality enters the row bound. This keeps powers of
the ambient logarithm out of the final cubic moment.
-/

@[expose] public section

open Filter Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

variable {δ a b D H E θ : ℝ} {X : ℕ} {w : ℕ → ℝ} {ξ : ℕ → ℂ}
variable {S : Finset ℤ}

private theorem large_spacing (hδ : 0 < δ) (hw : 0 < log (X:ℝ)) (θ : ℝ)
    (i j : ℤ) :
    (1+log (X:ℝ) * |gridArg X δ θ i - gridArg X δ θ j|)⁻¹ ≤
      (1+10/δ) * (1+|(j:ℝ)-i|)⁻¹ := by
  rw [gridArg_sub,abs_div,gridScale,abs_of_pos (by positivity : 0 < 10/δ*log (X:ℝ)),abs_sub_comm]
  let t := |(j:ℝ)-i|
  have ht : 0 ≤ t := abs_nonneg _
  have h : 0 < 10/δ := by positivity
  rw [show log (X:ℝ) * (t/(10/δ*log (X:ℝ))) = t/(10/δ) by field_simp,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  change 1+t ≤ _
  have he : t / (10/δ) * (10/δ) = t := div_mul_cancel₀ _ h.ne'
  nlinarith [div_nonneg ht h.le]

private def test (X : ℕ) (δ θ : ℝ) (i : ℤ) (n : ℕ) :=
  phase (gridArg X δ θ i * log (n:ℝ))

private theorem large_row (hδ : 0 < δ) (hw : 0 < log (X:ℝ)) (hD : 0 < D)
    (hw' : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖∑ n ∈ band X a b, (w n:ℂ) * phase (v * log (n:ℝ))‖ ≤
        D / (1+log (X:ℝ)*|v|) + E)
    (hS : S ⊆ prodGrid X δ) (θ : ℝ) (i : ℤ) (hi : i ∈ S) :
    (∑ j ∈ S, ‖∑ n ∈ band X a b,
      (w n:ℂ) * (test X δ θ i n * conj (test X δ θ j n))‖) ≤
      (2*D*(1+10/δ)) * (1+log (S.card:ℝ)) + S.card * E := by
  have hQ : 0 < gridScale X δ := by unfold gridScale; positivity
  have h (j : ℤ) (hj : j ∈ S) :
      ‖∑ n ∈ band X a b, (w n:ℂ) * (test X δ θ i n * conj (test X δ θ j n))‖ ≤
      D * (1+10/δ) * (1+|(j:ℝ)-i|)⁻¹ + E := by
    simp only [test, ← phase_sub, ← sub_mul]
    refine (hw' _ (gridArg_diameter hQ (hS hi) (hS hj))).trans ?_
    rw [div_eq_mul_inv D, mul_assoc D]
    exact add_le_add (mul_le_mul_of_nonneg_left (large_spacing hδ hw θ i j) hD.le) le_rfl
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_of_nonneg_left (sum_inv_dist_le (fun j => j) Function.injective_id S i)
    (by positivity)).trans_eq (by ring)


private def roughCoef (X : ℕ) (δ : ℝ) (ξ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (rho ⌊(X:ℝ)^δ⌋₊ n:ℂ) * ξ n / n

private theorem roughCoef_le (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (h : ∀ n, rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ w n) (n : ℕ) :
    ‖roughCoef X δ ξ n‖ ≤ w n := by
  rw [roughCoef,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rho_nonneg _ _),Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (rho_nonneg _ _) (hξ n)) (by positivity)).trans (h n)

private theorem rough_grid_sum (X : ℕ) (δ a b θ : ℝ) (ξ : ℕ → ℂ) (i : ℤ) :
    gridPoly X δ a b ξ θ i =
      ∑ n ∈ band X a b, roughCoef X δ ξ n * test X δ θ i n := by
  unfold gridPoly harmonic roughCoef test
  exact sum_congr rfl (fun i _ => by ring)

private theorem large_trivial (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (h : ∀ n, rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ w n)
    (hm : (∑ n ∈ band X a b, w n) ≤ H) (θ : ℝ) (i : ℤ) :
    ‖gridPoly X δ a b ξ θ i‖ ≤ H := by
  rw [rough_grid_sum]
  exact (norm_sum_le_of_le (band X a b) (fun n _ => by
    rw [norm_mul,test,norm_phase,mul_one]; exact roughCoef_le hξ h n)).trans hm

private theorem large_rank_algebra {r L T : ℝ}
    (hr : 0 < r) (h : L^2*r^2 ≤ H * (r * (T + r*E))) (he : 2*H*E ≤ L^2) :
    L^2*r ≤ 2*H*T := by
  have h₁ : L^2*r ≤ H*(T+r*E) :=
    (mul_le_mul_iff_left₀ hr).mp (by linarith only [h])
  linarith only [h₁,mul_le_mul_of_nonneg_right he hr.le]


private theorem large_rank (hδ : 0 < δ) (hw : 0 < log (X:ℝ)) (hD : 0 < D)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (hn : ∀ n, 0 ≤ w n) (h : ∀ n, rho ⌊(X:ℝ)^δ⌋₊ n / n ≤ w n)
    (hm : (∑ n ∈ band X a b, w n) ≤ H)
    (hw' : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖∑ n ∈ band X a b, (w n:ℂ) * phase (v * log (n:ℝ))‖ ≤
        D / (1+log (X:ℝ)*|v|) + E)
    (hS : S ⊆ prodGrid X δ) (hS' : S.Nonempty)
    {L : ℝ} (hL : 0 ≤ L) (he : 2*H*E ≤ L^2)
    (hf : ∀ i ∈ S, L ≤ ‖gridPoly X δ a b ξ θ i‖) :
    L^2 * S.card ≤ (2*H*(2*D*(1+10/δ))) * (1+log (S.card:ℝ)) := by
  have h₀ := prod_gram_le S (band X a b) (test X δ θ) (roughCoef X δ ξ) w w L hL
    (fun n _ => hn n) (fun n _ => hn n)
    (fun n _ => by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (roughCoef_le hξ h n) 2)
    (fun i hi => by rw [← rough_grid_sum]; exact hf i hi)
  set A := 2*D*(1+10/δ)
  have hr := sum_le_card_nsmul S (fun i =>
    ∑ j ∈ S, ‖∑ n ∈ band X a b,
      (w n:ℂ) * (test X δ θ i n * conj (test X δ θ j n))‖)
    (A * (1+log (S.card:ℝ)) + S.card * E) (large_row hδ hw hD hw' hS θ)
  rw [nsmul_eq_mul] at hr
  have hH := (sum_nonneg (fun n _ => hn n)).trans hm
  have h₁ := h₀.trans (mul_le_mul hm hr
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hH)
  exact (large_rank_algebra (by exact_mod_cast card_pos.mpr hS') h₁ he).trans_eq (by ring)

def HasRoughCancellation (δ a b : ℝ) (ξ : ℕ → ℂ) : Prop :=
  ∀ t ε : ℝ, 0 < t → 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ u : ℝ,
    t ≤ |u| → |u| ≤ (X:ℝ)^2 → ‖harmonic X ⌊(X:ℝ)^δ⌋₊ a b ξ u‖ ≤ ε

private theorem large_cubic (hδ : 0 < δ) (ha : δ ≤ a) (hab : a ≤ b)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) :
    ∃ κ C H : ℝ, 0 < κ ∧ 0 < C ∧ 0 < H ∧
      ∀ᶠ X : ℕ in atTop, ∀ θ : ℝ,
        (∀ i, ‖gridPoly X δ a b ξ θ i‖ ≤ H) ∧
        ∀ S ⊆ prodGrid X δ, (∀ i ∈ S, (X:ℝ)^(-κ) ≤ ‖gridPoly X δ a b ξ θ i‖) →
        ∀ U : ℝ, (∀ i ∈ S, ‖gridPoly X δ a b ξ θ i‖ ≤ U) →
          (∑ i ∈ S, ‖gridPoly X δ a b ξ θ i‖^3) ≤ C * √U := by
  obtain ⟨H,D,κ,hH,hD,hκ,hk⟩ := harmonic_kernel hδ ha hab
  obtain ⟨C,hC,hc⟩ := cube_moment (ι := ℤ)
    (show 0 < 2*H*(2*D*(1+10/δ)) by positivity)
  refine ⟨κ/4,C,H,by positivity,hC,hH,?_⟩
  have hpow := pow_dominates (show -κ < -(κ/4)*(2:ℕ) by push_cast; linarith) (2*H)
  filter_upwards [hk,hpow,eventually_ge_atTop 2] with X hk hpow hX
  obtain ⟨w,hn,h,hm,hw⟩ := hk
  intro θ
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  rw [rpow_mul_natCast (by linarith : 0 ≤ (X:ℝ))] at hpow
  refine ⟨large_trivial hξ h hm θ,?_⟩
  intro S hS hS' U hU
  refine hc S (fun i => ‖gridPoly X δ a b ξ θ i‖) U
    (fun i hi => ⟨norm_nonneg _,hU i hi⟩) ?_
  intro T hT i hi hmin
  exact large_rank hδ (log_pos hx) hD hξ hn h hm hw (hT.trans hS)
    ⟨i,hi⟩ (norm_nonneg _) (hpow.trans
      (pow_le_pow_left₀ (by positivity) (hS' i (hT hi)) 2)) hmin


theorem hasProdLarge_of_cancellation (hδ : 0 < δ) (ha : δ ≤ a) (hab : a ≤ b)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hcan : HasRoughCancellation δ a b ξ) :
    HasProdLarge δ a b ξ := by
  obtain ⟨κ,C,H,hκ,hC,hH,h⟩ := large_cubic hδ ha hab hξ
  refine ⟨κ,C*√H,hκ,by positivity,?_,?_⟩
  · filter_upwards [h] with X hX
    intro θ _
    exact (hX θ).2 _ (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
      H (fun i _ => (hX θ).1 i)
  intro t ε ht he
  let U := (ε/C)^2
  have hU : 0 < U := by unfold U; positivity
  filter_upwards [h,hcan t U ht hU,eventually_ge_atTop 2] with X hX hf hx
  intro θ hθ
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hw := log_pos hx'
  have hq : 0 < gridScale X δ := by unfold gridScale; positivity
  have hg : (X:ℝ)^(0.34:ℝ) ≤ (X:ℝ)^2 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hx'.le (by norm_num)
  have hu (j : ℤ) (hj : j ∈ prodGrid X δ) : |gridArg X δ θ j| ≤ (X:ℝ)^2 := by
    have h₀ := gridArg_abs (θ := θ) hq hj
    have h₁ := abs_add_le (gridArg X δ θ j - θ) θ
    rw [sub_add_cancel] at h₁
    linarith [sq_nonneg (X:ℝ)]
  refine le_trans ((hX θ).2 _ (filter_subset _ _)
    (fun j hj => (mem_filter.mp hj).2.1) U ?_) ?_
  · intro j hj
    obtain ⟨hj,_,htj⟩ := mem_filter.mp hj
    exact hf _ htj (hu _ hj)
  · exact le_of_eq (by unfold U; rw [sqrt_sq (by positivity),mul_div_cancel₀ _ hC.ne'])

end Erdos470.Elementary
end
