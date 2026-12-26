module

public import Weird470.ProdMean

/-!
# A finite Fejér mean

The mesh has 2X+1 equally spaced points in the period. Differences of
indices in a length-L sum supply the triangular Fourier coefficients.
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
open scoped ComplexConjugate
noncomputable section
namespace Erdos470.Elementary

def logMesh (X : ℕ) : Finset ℤ := Icc (-(X:ℤ)) X
def meshSize (X : ℕ) := 2 * (X:ℝ) + 1
def meshStep (X : ℕ) (δ : ℝ) := gridScale X δ / meshSize X
def gridFreq (X : ℕ) (δ : ℝ) (j : ℤ) := (j:ℝ) / gridScale X δ

def fejerShape (L : ℕ) (t : ℝ) : ℝ :=
  ‖∑ l ∈ range L, phase ((l:ℝ) * t)‖^2

def fejerMass (X : ℕ) (δ x : ℝ) (i : ℤ) : ℝ :=
  fejerShape (gridRadius X δ) (x/gridScale X δ - (i:ℝ)/meshSize X) /
    ((gridRadius X δ:ℝ) * meshSize X)

def fejerPair (L : ℕ) (j : ℤ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter (fun p => (p.1:ℤ) - p.2 = j)

def triWeight (L : ℕ) (j : ℤ) : ℝ := (fejerPair L j).card / (L:ℝ)

def meshSupport (X : ℕ) (δ Y d e : ℝ) : Finset ℤ :=
  (logMesh X).filter fun i => d / Y < meshStep X δ * i ∧ meshStep X δ * i ≤ e / Y

def smoothTest (X : ℕ) (δ Y d e x : ℝ) : ℝ :=
  Y * ∑ i ∈ meshSupport X δ Y d e, fejerMass X δ x i

def sharpFreq (X : ℕ) (δ Y d e : ℝ) (j : ℤ) : ℂ :=
  ((meshStep X δ * Y : ℝ) : ℂ) *
    ∑ i ∈ meshSupport X δ Y d e, phase ((i:ℝ) * (-(j:ℝ)/meshSize X))

variable {X L : ℕ} {δ Y d e x t : ℝ} {i j : ℤ}

theorem logMesh_card (X : ℕ) : ((logMesh X).card:ℝ) = meshSize X := by
  have h : (logMesh X).card = 2*X + 1 := by rw [logMesh, Int.card_Icc]; omega
  rw [h, meshSize]
  push_cast
  rfl

theorem meshSize_pos (X : ℕ) : 0 < meshSize X := by unfold meshSize; positivity

theorem meshSize_ge_one (X : ℕ) : 1 ≤ meshSize X :=
  le_add_of_nonneg_left (by positivity)

theorem meshStep_pos (hQ : 0 < gridScale X δ) : 0 < meshStep X δ :=
  div_pos hQ (meshSize_pos X)

theorem logMesh_abs (hi : i ∈ logMesh X) : |(i:ℝ)| ≤ X := by
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  exact abs_le.mpr ⟨by exact_mod_cast hi₁, by exact_mod_cast hi₂⟩

theorem grid_index_abs (hL : gridRadius X δ ≤ X) (hj : j ∈ prodGrid X δ) :
    |-(j:ℝ) / meshSize X| ≤ 1/2 := by
  have h₁ : |(j:ℝ)| ≤ gridRadius X δ := logMesh_abs hj
  have h₂ : (gridRadius X δ:ℝ) ≤ X := by exact_mod_cast hL
  rw [abs_div, abs_neg, abs_of_pos (meshSize_pos X), div_le_iff₀ (meshSize_pos X),
    meshSize]
  linarith

theorem fejerMass_nonneg (X : ℕ) (δ x : ℝ) (i : ℤ) : 0 ≤ fejerMass X δ x i := by
  unfold fejerMass fejerShape meshSize
  positivity

theorem triWeight_nonneg (L : ℕ) (j : ℤ) : 0 ≤ triWeight L j := by
  unfold triWeight
  positivity

theorem triWeight_le_one (hL : 0 < L) (j : ℤ) : triWeight L j ≤ 1 := by
  have hcard : (fejerPair L j).card ≤ (range L).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq heq
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      exact Prod.ext heq (by omega)
  rw [triWeight, div_le_iff₀ (show 0 < (L:ℝ) by positivity), one_mul]
  rw [card_range] at hcard
  exact_mod_cast hcard

theorem triWeight_zero (hL : 0 < L) : triWeight L 0 = 1 := by
  have hcard : (fejerPair L 0).card = (range L).card := by
    refine card_bij' (fun p _ => p.1) (fun l _ => (l,l)) ?_ ?_ ?_ ?_
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro l hl
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hl,hl⟩, sub_self _⟩
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      exact Prod.ext rfl (by dsimp; omega)
    · exact fun _ _ => rfl
  rw [triWeight, hcard, card_range, div_self (by positivity)]

theorem prod_phase_int (j : ℤ) : phase (j:ℝ) = 1 := by
  rw [phase, Complex.ofReal_intCast, mul_comm _ (j:ℂ), Complex.exp_int_mul_two_pi_mul_I]

private theorem mesh_orthogonal (hL : gridRadius X δ ≤ X) (hj : j ∈ prodGrid X δ)
    (hj' : j ≠ 0) :
    (∑ i ∈ logMesh X, phase ((i:ℝ) * (-(j:ℝ)/meshSize X))) = 0 := by
  let t := -(j:ℝ) / meshSize X
  have hd := meshSize_pos X
  have ht : 0 < |t| := abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr
    (Int.cast_ne_zero.mpr hj')) hd.ne')
  have hne : phase t - 1 ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by positivity) (le_norm_phase_sub_one (grid_index_abs hL hj)))
  apply (mul_eq_zero.mp (show (∑ i ∈ logMesh X, phase ((i:ℝ)*t)) * (phase t - 1) = 0
    from ?_)).resolve_right hne
  rw [logMesh, prod_geometric_id]
  have hD : (((X:ℤ) + 1 - -(X:ℤ)).toNat:ℝ) = meshSize X := by
    simpa only [logMesh, Int.card_Icc] using logMesh_card X
  have heq : ((↑(-(X:ℤ)):ℝ) + meshSize X) * t =
      (↑(-(X:ℤ)):ℝ) * t + ((-j:ℤ):ℝ) := by
    rw [add_mul, Int.cast_neg j]
    unfold t
    rw [mul_div_cancel₀ _ hd.ne']
  rw [hD, heq, phase_add, prod_phase_int, mul_one, sub_self]

private theorem shape_eq_pairs (L : ℕ) (t : ℝ) :
    (fejerShape L t : ℂ) =
      ∑ p ∈ range L ×ˢ range L, phase ((((p.1:ℤ)-p.2:ℤ):ℝ)*t) := by
  rw [fejerShape, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro m _
  rw [← phase_sub]
  congr 1
  push_cast
  ring

private theorem shape_eq_freq (X : ℕ) (δ t : ℝ) :
    (fejerShape (gridRadius X δ) t : ℂ) =
      ∑ j ∈ prodGrid X δ, ((fejerPair (gridRadius X δ) j).card:ℂ) * phase ((j:ℝ)*t) := by
  let L := gridRadius X δ
  let g (p : ℕ × ℕ) := (p.1:ℤ)-p.2
  have hm (p : ℕ × ℕ) (hp : p ∈ range L ×ˢ range L) : g p ∈ prodGrid X δ := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    rw [mem_range] at h₁ h₂
    rw [prodGrid_mem]
    change -(L:ℤ) ≤ g p ∧ g p ≤ (L:ℤ)
    unfold g
    constructor <;> omega
  rw [shape_eq_pairs, ← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j _
  change (∑ p ∈ fejerPair L j, phase ((g p:ℝ) * t)) = _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp => by rw [show g p = j from (mem_filter.mp hp).2]

/-- Fourier expansion on the grid of §4. -/
theorem fejerMass_eq (X : ℕ) (δ x : ℝ) (i : ℤ) :
    (fejerMass X δ x i : ℂ) =
      ∑ j ∈ prodGrid X δ, (triWeight (gridRadius X δ) j : ℂ) / (meshSize X : ℂ) *
        phase (gridFreq X δ j * x) * phase ((i:ℝ) * (-(j:ℝ)/meshSize X)) := by
  rw [fejerMass, Complex.ofReal_div, shape_eq_freq, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [show (j:ℝ) * (x / gridScale X δ - i / meshSize X) =
      gridFreq X δ j * x + i * (-(j:ℝ)/meshSize X) by unfold gridFreq; ring, phase_add]
  unfold triWeight
  push_cast
  ring

theorem fejerMass_total (hL : 0 < gridRadius X δ) (hL' : gridRadius X δ ≤ X) (x : ℝ) :
    (∑ i ∈ logMesh X, fejerMass X δ x i) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [fejerMass_eq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [sum_eq_single 0]
  · have hd : (meshSize X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (meshSize_pos X).ne'
    have hcard : ((logMesh X).card : ℂ) = (meshSize X : ℂ) := by
      exact_mod_cast congrArg Complex.ofReal (logMesh_card X)
    simp [triWeight_zero hL, gridFreq, hcard, hd]
  · intro j hj hj'
    rw [mesh_orthogonal hL' hj hj', mul_zero]
  · intro h
    exfalso
    exact h (prodGrid_mem.mpr ⟨by omega, by omega⟩)

theorem smoothTest_eq (hQ : 0 < gridScale X δ) (Y d e x : ℝ) :
    (smoothTest X δ Y d e x : ℂ) =
      ∑ j ∈ prodGrid X δ, (triWeight (gridRadius X δ) j : ℂ) *
        sharpFreq X δ Y d e j / (gridScale X δ : ℂ) * phase (gridFreq X δ j * x) := by
  have hQ' : (gridScale X δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  rw [smoothTest, Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [fejerMass_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  unfold sharpFreq meshStep
  generalize (∑ i ∈ meshSupport X δ Y d e, phase ((i:ℝ) * (-(j:ℝ)/meshSize X))) = z
  push_cast
  field_simp

end Erdos470.Elementary
end
