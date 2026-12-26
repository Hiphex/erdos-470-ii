module

public import Weird470.ProdDefs
public import Weird470.RoughFactors

/-!
# Multiplication of the rough polynomials

Group a rectangular sum by the product of its coordinates. Roughness gives
a bound on every coefficient independent of the size parameter.
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary

variable {k X n : ℕ} {δ a b : ℝ}

def prodBox (X : ℕ) (a b : Fin k → ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => band X (a i) (b i)

def boxWeight (X : ℕ) (δ : ℝ) (ξ : Fin k → ℕ → ℂ) (v : Fin k → ℕ) : ℂ :=
  ∏ i, (rho ⌊(X:ℝ)^δ⌋₊ (v i) : ℂ) * ξ i (v i)

def boxCoeff (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ v ∈ prodBox X a b with (∏ i, v i) = n, boxWeight X δ ξ v

/-- A weighted integral of a function of the log product. -/
def boxSum (X : ℕ) (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ)
    (θ : ℝ) (test : ℝ → ℝ) : ℂ :=
  ∑ v ∈ prodBox X a b,
    let n := ∏ i, v i
    (log (X:ℝ) : ℂ) * boxWeight X δ ξ v / n *
      phase (θ * log (n:ℝ)) * (test (log ((n:ℝ)/X)) : ℂ)

/-- A sharp interval in the log coordinate, with the reciprocal scale in front. -/
def sharpTest (Y d e : ℝ) (x : ℝ) : ℝ := if d / Y < x ∧ x ≤ e / Y then Y else 0

open Filter in
def HasSharpBox (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ) : Prop :=
  (∀ C ε : ℝ, 0 < C → 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
    ∀ Y d e θ : ℝ, (X:ℝ)^((1:ℝ)/3) ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C → A * Y ≤ |θ| → |θ| ≤ (X:ℝ)^2 / 2 →
      ‖boxSum X δ a b ξ θ (sharpTest Y d e)‖ ≤ ε) ∧
  (∀ C B ε : ℝ, 0 < C → 0 < B → 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ Y d e : ℝ, (X:ℝ)^((1:ℝ)/3) ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C →
      ‖boxSum X δ a b ξ 0 (sharpTest Y d e) -
        (((e-d)/B:ℝ):ℂ) * boxSum X δ a b ξ 0 (sharpTest 1 0 B)‖ ≤ ε)

theorem prod_mem_band_iff : n ∈ band X a b ↔ (X:ℝ)^a < n ∧ (n:ℝ) ≤ (X:ℝ)^b := by
  rw [band, mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)]

theorem prod_band_pos (h : n ∈ band X a b) : 0 < n := by
  exact (Nat.cast_pos (α := ℝ)).mp
    (lt_of_le_of_lt (by positivity) (prod_mem_band_iff.mp h).1)

theorem prod_band_log_le (hX : 0 < X) (h : n ∈ band X a b) :
    log (n:ℝ) ≤ b * log (X:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos h
  exact (Real.log_le_log hp (prod_mem_band_iff.mp h).2).trans_eq
    (Real.log_rpow (by positivity) _)

variable {a b : Fin k → ℝ} {v : Fin k → ℕ}

theorem mem_prodBox : v ∈ prodBox X a b ↔ ∀ i, v i ∈ band X (a i) (b i) :=
  Fintype.mem_piFinset

theorem prodBox_pos (hv : v ∈ prodBox X a b) (i : Fin k) : 0 < v i :=
  prod_band_pos (mem_prodBox.mp hv i)

theorem prodBox_band (hk : 0 < k) (hX : 0 < X) (hv : v ∈ prodBox X a b) :
    (∏ i, v i) ∈ band X (∑ i, a i) (∑ i, b i) := by
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hX
  have hm (i : Fin k) := prod_mem_band_iff.mp (mem_prodBox.mp hv i)
  rw [prod_mem_band_iff, Nat.cast_prod, Real.rpow_sum_of_pos hX', Real.rpow_sum_of_pos hX']
  exact ⟨prod_lt_prod₀ (fun _ _ => by positivity) (fun i _ => (hm i).1.le)
    ⟨⟨0,hk⟩, mem_univ _, (hm _).1⟩, prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => (hm i).2)⟩

private theorem prodBox_card_le (hv : 0 < n) :
    ((prodBox X a b).filter fun v => (∏ i, v i) = n).card ≤ (n.divisors.card)^k := by
  let D : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => n.divisors
  have hd : D.card = n.divisors.card ^ k := by simp [D, Fintype.card_piFinset]
  rw [← hd]
  apply card_le_card
  intro v hv'
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hv').2 ▸ dvd_prod_of_mem v (mem_univ i), hv.ne'⟩

variable {ξ : Fin k → ℕ → ℂ}

theorem boxWeight_le_one (hξ : ∀ i n, ‖ξ i n‖ ≤ 1) :
    ‖boxWeight X δ ξ v‖ ≤ 1 := by
  rw [boxWeight, norm_prod]
  apply prod_le_one₀ (fun i _ => norm_nonneg _)
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rho_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rho_le_one _ _)).trans (hξ _ _)

theorem boxWeight_rough (hw : boxWeight X δ ξ v ≠ 0) :
    Rough ⌊(X:ℝ)^δ⌋₊ (∏ i, v i) := by
  apply rough_prod
  intro i hi
  by_contra hn
  apply hw
  apply prod_eq_zero hi
  simp [rho, hn]

theorem boxCoeff_bound (hδ : 0 < δ) (a b : Fin k → ℝ) (hξ : ∀ i n, ‖ξ i n‖ ≤ 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ n ∈ band X (∑ i, a i) (∑ i, b i), ‖boxCoeff X δ a b ξ n‖ ≤ M := by
  obtain ⟨C,hC⟩ := divisor_bound hδ (∑ i, b i)
  refine ⟨(C:ℝ)^k + 1, by simp, ?_⟩
  intro X hX n hn
  by_cases h : Rough ⌊(X:ℝ)^δ⌋₊ n
  · have h₁ := hC X hX n (prod_mem_band_iff.mp hn).2 h
    have h₂ := (prodBox_card_le (X:=X) (a:=a) (b:=b) (prod_band_pos hn)).trans
      (Nat.pow_le_pow_left h₁ k)
    unfold boxCoeff
    apply (norm_sum_le_of_le _ (fun v _ => boxWeight_le_one (X:=X) (δ:=δ) (v:=v) hξ)).trans
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact le_add_of_le_of_nonneg (by exact_mod_cast h₂) zero_le_one
  · have hz : boxCoeff X δ a b ξ n = 0 := by
      apply sum_eq_zero
      intro v hv
      by_contra hw
      exact h ((mem_filter.mp hv).2 ▸ boxWeight_rough hw)
    rw [hz, norm_zero]
    positivity

theorem sum_prodBox (hk : 0 < k) (hX : 0 < X) (F : ℕ → ℂ) :
    (∑ v ∈ prodBox X a b, boxWeight X δ ξ v * F (∏ i, v i)) =
      ∑ n ∈ band X (∑ i, a i) (∑ i, b i), boxCoeff X δ a b ξ n * F n := by
  rw [← sum_fiberwise_of_maps_to (g := fun v : Fin k → ℕ => ∏ i, v i)
    (fun _ hv => prodBox_band (a:=a) (b:=b) hk hX hv)]
  apply sum_congr rfl
  intro n _
  rw [boxCoeff, Finset.sum_mul]
  exact sum_congr rfl fun _ hv => by rw [(mem_filter.mp hv).2]

theorem phase_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]

theorem prod_harmonic_eq (hk : 0 < k) (hX : 0 < X) (u : ℝ) :
    (∏ i, harmonic X ⌊(X:ℝ)^δ⌋₊ (a i) (b i) (ξ i) u) =
      ∑ n ∈ band X (∑ i, a i) (∑ i, b i),
        (boxCoeff X δ a b ξ n / n) * phase (u * log (n:ℝ)) := by
  let F (n : ℕ) := phase (u * log (n:ℝ)) / n
  trans ∑ v ∈ prodBox X a b, boxWeight X δ ξ v * F (∏ i, v i)
  · unfold harmonic
    rw [Finset.prod_univ_sum (κ := fun _ : Fin k => ℕ)]
    apply sum_congr rfl
    intro v hv
    have hv' (i : Fin k) (_ : i ∈ univ) : (v i:ℝ) ≠ 0 :=
      (Nat.cast_ne_zero.mpr (prodBox_pos hv i).ne')
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    unfold F boxWeight
    rw [Nat.cast_prod, Real.log_prod hv', Finset.mul_sum, phase_sum, Nat.cast_prod,
      mul_div_assoc]
  · rw [sum_prodBox hk hX]
    exact sum_congr rfl fun n _ => by unfold F; ring

theorem harmonic_pow_eq (m : ℕ) (hm : 0 < m) (hX : 0 < X) (δ a b : ℝ)
    (ξ : ℕ → ℂ) (u : ℝ) :
    (harmonic X ⌊(X:ℝ)^δ⌋₊ a b ξ u) ^ m =
      ∑ n ∈ band X (m*a) (m*b),
        (boxCoeff X δ (fun _ : Fin m => a) (fun _ => b) (fun _ => ξ) n / n) *
          phase (u * log (n:ℝ)) := by
  simpa using prod_harmonic_eq (ξ:=fun _ => ξ) (a:=fun _ => a) (b:=fun _ => b) (δ:=δ)
    hm hX u

end Erdos470.Elementary
end
