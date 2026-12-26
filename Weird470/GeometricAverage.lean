module

public import Weird470.FejerAverage

/-!
# Geometric sums over perturbed, separated frequencies

A partition by distance from the nearest integer accounts for all
frequencies, including ones at integers. The perturbation is allowed
to be as large as the inverse length of the geometric sums.
-/

@[expose] public section

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {X ℓ b : ℕ} {θ P d : ℝ}

private def shell (ℓ : ℕ) (θ : ℝ) := ⌊(ℓ:ℝ) * gap θ⌋₊ + 1

private lemma shell_mem (hℓ : 1 ≤ ℓ) (θ : ℝ) : shell ℓ θ ∈ Icc 1 ℓ := by
  rw [mem_Icc, shell]
  refine ⟨by omega, ?_⟩
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  exact (Nat.floor_lt (mul_nonneg hp.le (gap_nonneg _))).mpr
    (by nlinarith [gap_le_half θ])

private lemma shell_size (hb : shell ℓ θ = b) :
    (b:ℝ)-1 ≤ (ℓ:ℝ)*gap θ ∧ (ℓ:ℝ)*gap θ ≤ b := by
  subst b
  unfold shell
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _)), (Nat.lt_floor_add_one _).le⟩

private lemma geom_on_shell (hb : shell ℓ θ = b) :
    geom ℓ θ ≤ 2*ℓ*(b:ℝ)⁻¹ := by
  have hbp : 1 ≤ b := by rw [← hb, shell]; omega
  have hp : (0:ℝ) < b := by exact_mod_cast hbp
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  by_cases h : b = 1
  · have he : geom ℓ θ ≤ (ℓ:ℝ) := by
      unfold geom
      exact (norm_sum_le _ _).trans_eq (by simp)
    rw [h, Nat.cast_one, mul_one]
    exact he.trans (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
  have he : geom ℓ θ * (2*gap θ) ≤ 1 := by
    simpa only [Nat.Ico_zero_eq_range, geom] using geom_interval 0 ℓ θ
  have hm : (b:ℝ) ≤ (2*gap θ)*ℓ := by
    linarith [(shell_size hb).1, show 2 ≤ (b:ℝ) by exact_mod_cast (by omega : 2 ≤ b)]
  apply (mul_le_mul_of_nonneg_left hm (geom_nonneg _ _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he.trans (by norm_num : (1:ℝ) ≤ 2)) (by positivity)

private lemma shell_gap {x : ℝ} (hℓ : 1 ≤ ℓ) (hb : shell ℓ θ = b)
    (hx : |θ - x| ≤ 1/(ℓ:ℝ)) :
    (0 ≤ θ - round θ → gap ((b:ℝ)/ℓ - x) ≤ 2/(ℓ:ℝ)) ∧
    (¬0 ≤ θ - round θ → gap (-((b:ℝ)/ℓ) - x) ≤ 2/(ℓ:ℝ)) := by
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hm : ((b:ℝ)-1)/ℓ ≤ gap θ := (div_le_iff₀' hp).mpr (shell_size hb).1
  have hn : gap θ ≤ (b:ℝ)/ℓ := (le_div_iff₀' hp).mpr (shell_size hb).2
  rw [sub_div] at hm
  rw [abs_le] at hx
  have he : (2:ℝ)/ℓ = 1/ℓ + 1/ℓ := by ring
  constructor <;> intro hs <;> apply (gap_le _ (-round θ)).trans <;> rw [Int.cast_neg, abs_le]
  · rw [gap, abs_of_nonneg hs] at hm hn
    constructor <;> linarith
  · rw [gap, abs_of_neg (lt_of_not_ge hs)] at hm hn
    constructor <;> linarith

variable {ι : Type} [LinearOrder ι] {s : Finset ι} {f y : ι → ℝ}

private lemma perturbed_count (hℓ : 1 ≤ ℓ) (hd : 0 < d) (hP : 1/2 ≤ P)
    (hdℓ : (ℓ:ℝ)*d ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ P)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j → f j + d ≤ f i)
    (hy : ∀ i ∈ s, |y i - f i| ≤ 1/(ℓ:ℝ)) (b : ℕ) :
    ((s.filter fun i => shell ℓ (y i) = b).card:ℝ) ≤ 50 * P / (ℓ*d) := by
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hw (t : Finset ι) (ht : t ⊆ s) (a : ℝ)
      (ha : ∀ i ∈ t, gap (a - f i) ≤ 2 / (ℓ:ℝ)) :
      (t.card:ℝ) ≤ 25 * P / (ℓ*d) := by
    have he := near_integer_count (L := a - P) (R := a) hd
      (show 0 ≤ 2/(ℓ:ℝ) by positivity) (by linarith)
      (fun i hi => by obtain ⟨hu,hv⟩ := hf i (ht hi); exact ⟨by linarith, by linarith⟩)
      (fun i hi j hj hij => by linarith [hs i (ht hi) j (ht hj) hij]) ha
    apply he.trans
    have h₁ : a - (a-P) + 2 ≤ 5*P := by linarith
    have h₂ : 1 + 2*(2/(ℓ:ℝ))/d ≤ 5/(ℓ*d) := by field_simp; linarith
    have h₃ : 0 ≤ P := by linarith
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)
  let t := s.filter fun i => shell ℓ (y i) = b
  let p := fun i => 0 ≤ y i - round (y i)
  have hu := hw (t.filter p)
    ((filter_subset _ _).trans (filter_subset _ _)) ((b:ℝ)/ℓ) (by
      intro i hi
      obtain ⟨hi,hs'⟩ := mem_filter.mp hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact (shell_gap hℓ hb (hy i hi)).1 hs')
  have hv := hw (t.filter fun i => ¬p i)
    ((filter_subset _ _).trans (filter_subset _ _)) (-((b:ℝ)/ℓ)) (by
      intro i hi
      obtain ⟨hi,hs'⟩ := mem_filter.mp hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact (shell_gap hℓ hb (hy i hi)).2 hs')
  change (t.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not p, Nat.cast_add]
  exact (add_le_add hu hv).trans_eq (by ring)



theorem geom_perturbed (hℓ : 1 ≤ ℓ) (hℓX : ℓ ≤ 2*X+2) (hd : 0 < d) (hP : 1/2 ≤ P)
    (hdℓ : (ℓ:ℝ)*d ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ P)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j → f j + d ≤ f i)
    (hy : ∀ i ∈ s, |y i - f i| ≤ 1/(ℓ:ℝ)) :
    ∑ i ∈ s, geom ℓ (y i) ≤ 100*P/d * logScale X := by
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hP' : 0 < P := by linarith
  have hm (i : ι) (_ : i ∈ s) : shell ℓ (y i) ∈ Icc 1 ℓ := shell_mem hℓ _
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_reciprocals hℓX)
    (show 0 ≤ 100*P/d by positivity))
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  apply le_trans (sum_le_card_nsmul _ _ (2*ℓ*(b:ℝ)⁻¹) (fun i hi =>
    geom_on_shell (mem_filter.mp hi).2))
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (perturbed_count hℓ hd hP hdℓ hf hs hy b)
    (by positivity : 0 ≤ 2*ℓ*(b:ℝ)⁻¹)).trans_eq (by field_simp; ring)


end PrimeReduction.Lattice
end
