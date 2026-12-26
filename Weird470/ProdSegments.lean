module

public import Weird470.ProdSquare

/-!
# The second large-value bound

On each segment of suitable length the square-root term of the kernel
estimate can be absorbed into the left side of the Gram inequality.
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

private theorem prod_partition {ι : Type} (S : Finset ι) (u : ι → ℝ)
    {θ T L A B : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (hB : 0 ≤ B)
    (hu : ∀ i ∈ S, |u i - θ| ≤ T)
    (hseg : ∀ E ⊆ S, (∀ i ∈ E, ∀ j ∈ E, |u i - u j| ≤ L) → (E.card:ℝ) * A ≤ B) :
    (S.card:ℝ) * A ≤ (1 + 2*T/L) * B := by
  let v i := u i - θ + T
  let f i := ⌊v i / L⌋₊
  let m := ⌊2*T/L⌋₊ + 1
  have hv (i : ι) (hi : i ∈ S) : 0 ≤ v i ∧ v i ≤ 2*T := by
    have := abs_le.mp (hu i hi)
    unfold v
    constructor <;> linarith
  have hf (i : ι) (hi : i ∈ S) : (f i:ℝ) * L ≤ v i ∧ v i < ((f i:ℝ) + 1)*L :=
    ⟨(le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg (hv i hi).1 hL.le)),
     (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)⟩
  have hmap : Set.MapsTo f ↑S ↑(range m) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hv i hi).2 hL.le)))
  have hcard : (m:ℝ) ≤ 1 + 2*T/L := by
    unfold m
    rw [Nat.cast_add, Nat.cast_one, add_comm]
    exact add_le_add_right (Nat.floor_le (by positivity)) _
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ range m, B := by
      apply sum_le_sum
      intro k _
      apply hseg _ (filter_subset _ _)
      intro i hi j hj
      obtain ⟨hi, hfi⟩ := mem_filter.mp hi
      obtain ⟨hj, hfj⟩ := mem_filter.mp hj
      have hi' := hf i hi
      have hj' := hf j hj
      rw [hfi] at hi'
      rw [hfj] at hj'
      unfold v at hi' hj'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hB

variable {X : ℕ} {δ b c θ M C V L : ℝ} {α : ℕ → ℂ} {E : Finset ℤ}

/-- The common bound for the row sum of 1/(1+|v|). -/
def prodRow (X : ℕ) (δ : ℝ) : ℝ :=
  1 + 2 * gridScale X δ * (1 + log ((prodGrid X δ).card:ℝ))

theorem prodRow_pos (hQ : 0 < gridScale X δ) : 0 < prodRow X δ := by
  have hl : 0 ≤ log ((prodGrid X δ).card:ℝ) :=
    Real.log_nonneg (by exact_mod_cast prodGrid_pos X δ)
  unfold prodRow
  positivity

private theorem prod_gram_sample (hX : 1 ≤ (X:ℝ)) (hc' : 0 ≤ c)
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹)
    (hV : 0 ≤ V) (hv : ∀ j ∈ E, V ≤ ‖samplePoly X δ b c α θ j‖) :
    V^2 * (E.card:ℝ)^2 ≤ M^2 * (1 + c * log (X:ℝ)) *
      ∑ i ∈ E, ∑ j ∈ E, ‖prodKernel X b c (gridArg X δ θ i - gridArg X δ θ j)‖ := by
  have ha (n : ℕ) (hn : n ∈ band X b c) :
      ‖α n‖^2 ≤ M^2 * (n:ℝ)⁻¹ * (n:ℝ)⁻¹ :=
    (pow_le_pow_left₀ (norm_nonneg _) (hα n hn) 2).trans_eq (by ring)
  have h := prod_gram_le E (band X b c)
    (fun i n => phase (gridArg X δ θ i * log (n:ℝ))) α
    (fun n => M^2 * (n:ℝ)⁻¹) (fun n => (n:ℝ)⁻¹) V hV
    (fun _ _ => by positivity) (fun _ _ => by positivity) ha hv
  simp_rw [← phase_sub, ← sub_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_mul_eq_div] at h
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prod_band_harmonic hX hc') (sq_nonneg _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _))

private theorem prod_kernel_row (hX : 1 ≤ (X:ℝ)) (hQ : 0 < gridScale X δ)
    (hC : 0 < C)
    (hKer : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖prodKernel X b c v‖ ≤ C * (log (X:ℝ)/(1 + |v|) + √|v| / (X:ℝ)^b))
    (hE : E ⊆ prodGrid X δ) {i : ℤ} (hi : i ∈ E)
    (hseg : ∀ j ∈ E, |gridArg X δ θ i - gridArg X δ θ j| ≤ L) :
    (∑ j ∈ E, ‖prodKernel X b c (gridArg X δ θ i - gridArg X δ θ j)‖) ≤
      C * (log (X:ℝ) * prodRow X δ + E.card * (√L/(X:ℝ)^b)) := by
  have hl : 0 ≤ log (X:ℝ) := Real.log_nonneg hX
  have hpt (j : ℤ) (hj : j ∈ E) :
      ‖prodKernel X b c (gridArg X δ θ i - gridArg X δ θ j)‖ ≤
        C * (log (X:ℝ) * (1 + |gridArg X δ θ i - gridArg X δ θ j|)⁻¹ +
          √L/(X:ℝ)^b) := by
    apply (hKer _ (gridArg_diameter hQ (hE hi) (hE hj))).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [← div_eq_mul_inv]
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hseg j hj)) (by positivity))
  apply (sum_le_sum hpt).trans
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (prod_grid_row hQ hE hi) hl) le_rfl) hC.le

/-- Coefficient and kernel constants in the Gram estimate. -/
def prodCost (X : ℕ) (c M C : ℝ) := M^2 * (1 + c * log (X:ℝ)) * C

private theorem absorb_segment {s V D W N : ℝ} (hs : 0 ≤ s) (hD : 0 < D)
    (hW : 0 ≤ W) (hN : 0 < N)
    (h : V^2 * s^2 ≤ D * s * (W + s * (√((V^2 * N / (2*D))^2) / N))) :
    s * V^2 ≤ 2 * D * W := by
  rcases hs.eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_mul]
    positivity
  rw [Real.sqrt_sq (by positivity)] at h
  have heq : D * s * (W + s * (V^2 * N / (2*D) / N)) =
      D * s * W + V^2 * s^2 / 2 := by
    field_simp
  rw [heq] at h
  apply (mul_le_mul_iff_of_pos_right h₀).mp
  linarith

private theorem prod_segment_bound (hX : 1 ≤ (X:ℝ)) (hQ : 0 < gridScale X δ) (hc : 0 ≤ c)
    (hM : 0 < M) (hC : 0 < C)
    (hKer : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖prodKernel X b c v‖ ≤ C * (log (X:ℝ)/(1 + |v|) + √|v| / (X:ℝ)^b))
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) (hE : E ⊆ prodGrid X δ)
    (hV : 0 ≤ V) (hv : ∀ j ∈ E, V ≤ ‖samplePoly X δ b c α θ j‖)
    (hseg : ∀ i ∈ E, ∀ j ∈ E, |gridArg X δ θ i - gridArg X δ θ j| ≤
      (V^2 * (X:ℝ)^b / (2 * prodCost X c M C))^2) :
    (E.card:ℝ) * V^2 ≤ 2 * prodCost X c M C * (log (X:ℝ) * prodRow X δ) := by
  have hX₀ : 0 < (X:ℝ) := by linarith
  have hW := Real.log_nonneg hX
  have hR := prodRow_pos hQ
  have hD : 0 < prodCost X c M C := by unfold prodCost; positivity
  apply absorb_segment (N:=(X:ℝ)^b) (by positivity) hD (by positivity) (by positivity)
  apply (prod_gram_sample hX hc hα hV hv).trans
  have hsum := sum_le_sum (s:=E) (fun i hi =>
    prod_kernel_row hX hQ hC hKer hE hi (hseg i hi))
  rw [sum_const, nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by unfold prodCost; ring)

private theorem segments_bound_aux {s V D W N T : ℝ} (hV : 0 < V) (hD : 0 < D)
    (hW : 0 ≤ W) (hN : 0 < N) (hT : 0 ≤ T)
    (h : s * V^2 ≤ (1 + 2*T/(V^2*N/(2*D))^2) * (2*D*W)) :
    s * V^6 ≤ 2*D*W * (1 + 8*D^2) * (V^4 + T/N^2) := by
  calc
    _ = s * V^2 * V^4 := by ring
    _ ≤ (1 + 2*T/(V^2*N/(2*D))^2) * (2*D*W) * V^4 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2*D*W * (V^4 + 8*D^2 * (T / N^2)) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_assoc (2*D*W)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [show 0 ≤ T/N^2 by positivity, show 0 ≤ D^2*V^4 by positivity]

def prodLevelCost (X : ℕ) (δ c M C : ℝ) :=
  2 * prodCost X c M C * (log (X:ℝ) * prodRow X δ) * (1 + 8 * (prodCost X c M C)^2)

/-- The second bound of (14), with a specified logarithmic factor. -/
theorem prod_level_second (hX : 1 ≤ (X:ℝ)) (hQ : 0 < gridScale X δ) (hc : 0 ≤ c)
    (hM : 0 < M) (hC : 0 < C)
    (hKer : ∀ v : ℝ, |v| ≤ (X:ℝ)^(0.34:ℝ) →
      ‖prodKernel X b c v‖ ≤ C * (log (X:ℝ)/(1 + |v|) + √|v| / (X:ℝ)^b))
    (hα : ∀ n ∈ band X b c, ‖α n‖ ≤ M * (n:ℝ)⁻¹) (hE : E ⊆ prodGrid X δ)
    (hV : 0 < V) (hv : ∀ j ∈ E, V ≤ ‖samplePoly X δ b c α θ j‖) :
    (E.card:ℝ)*V^6 ≤ prodLevelCost X δ c M C *
      (V^4 + (X:ℝ)^(0.34:ℝ) / ((X:ℝ)^b)^2) := by
  have hX₀ : 0 < (X:ℝ) := by linarith
  have hW := Real.log_nonneg hX
  have hR := prodRow_pos hQ
  have hD : 0 < prodCost X c M C := by unfold prodCost; positivity
  apply segments_bound_aux hV hD (by positivity) (by positivity) (by positivity)
  apply prod_partition E (gridArg X δ θ) (θ:=θ) (by positivity) (by positivity) (by positivity)
  · intro i hi
    exact (gridArg_abs hQ (hE hi)).trans (by linarith [show 0 ≤ (X:ℝ)^(0.34:ℝ) by positivity])
  · intro S hS hseg
    exact prod_segment_bound hX hQ hc hM hC hKer hα (hS.trans hE) hV.le
      (fun j hj => hv j (hS hj)) hseg

end Erdos470.Elementary
end
