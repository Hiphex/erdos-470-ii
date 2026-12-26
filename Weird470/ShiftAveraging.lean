module

public import Weird470.ShiftCRT
public import Weird470.WeightedShifts
public import Weird470.WeightedSlabLoss

/-!
# Reduction to the unweighted lattice in two residue classes

The four arithmetic weights expand into two independent divisor pairs.
The constant terms give the two shift densities exactly. The coefficient
mass appears only on the error term.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Lattice

variable {X H M A B R : ℕ} {D C : ℝ} {g c : ℕ → ℝ}

def resBox (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) (u v i j : ℕ) :=
  resSum s u i (fun m => resSum t v j (f m))

private lemma box_expand (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) (a b R : ℕ) (c : ℕ → ℝ) :
    (∑ m ∈ s, ∑ n ∈ t,
      (divisorSum R c m * divisorSum R c (m+a)) *
      (divisorSum R c n * divisorSum R c (n+b)) * f m n) =
    ∑ p ∈ compatible R a, ∑ q ∈ compatible R b, pairCoeff c p * pairCoeff c q *
      resBox s t f (shiftPeriod p) (shiftPeriod q) (crtResidue p a) (crtResidue q b) := by
  simp_rw [pair_expand,sum_mul_sum]
  simp only [sum_mul]
  simp_rw [sum_comm (s := t) (t := compatible R a)]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [sum_comm (s := t) (t := compatible R b)]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [resBox,resSum,sum_filter,mul_ite,ite_mul,zero_mul,mul_zero,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split <;> simp_all

theorem double_transfer (hc : Majorant R c C) (a b : ℕ)
    (s t : Finset ℕ) (f : ℕ → ℕ → ℝ) (Y : ℝ) (hD : 0 ≤ D)
    (h : ∀ u v i j, 1 ≤ u → u ≤ R^2 → 1 ≤ v → v ≤ R^2 →
      |resBox s t f u v i j - ((u:ℝ)*v)⁻¹ * Y| ≤ D) :
    |(∑ m ∈ s, ∑ n ∈ t,
      (divisorSum R c m * divisorSum R c (m+a)) *
      (divisorSum R c n * divisorSum R c (n+b)) * f m n) -
      shiftDensity R c a * shiftDensity R c b * Y| ≤ (R:ℝ)^4 * D := by
  rw [box_expand, shiftDensity_compatible, shiftDensity_compatible, sum_mul_sum]
  simp only [sum_mul,← sum_sub_distrib]
  have he := mul_le_mul (hc.compatible_mass a) (hc.compatible_mass b)
    (sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)
  rw [show (R:ℝ)^4=(R:ℝ)^2*R^2 by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right he hD)
  rw [sum_mul_sum]
  simp only [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hu,hu'⟩ := shiftPeriod_bounds (mem_filter.mp hp).1
  obtain ⟨hv,hv'⟩ := shiftPeriod_bounds (mem_filter.mp hq).1
  have bound := h _ _ (crtResidue p a) (crtResidue q b) hu hu' hv hv'
  rw [← abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (abs_nonneg _))
  rw [← abs_mul]
  exact le_of_eq (congrArg abs (by simp only [div_eq_mul_inv,mul_inv_rev]; ring))

def restrictedRow (X H : ℕ) (g : ℕ → ℝ) (a b v j m : ℕ) :=
  resSum (Icc 1 (X+H)) v j (fun n => box (productWeight X H g) m (m+a) n (n+b))

def RowApprox (X H M A B R : ℕ) (g : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ a b, a ≤ A → b ≤ B → ∀ u v i j, 1 ≤ u → u ≤ R^2 → 1 ≤ v → v ≤ R^2 →
    |resSum (Ico M (2*M)) u i (restrictedRow X H g a b v j) -
       ((u:ℝ)*v)⁻¹ * (∑ m ∈ Ico M (2*M), meanRow X H g a b m)| ≤ D

theorem shift_to_mean (hc : Majorant R c C) (hD : 0 ≤ D)
    (h : RowApprox X H M A B R g D) :
    |wShifted X H M A B g (divisorSum R c) -
      wMeanBlock X H M A B g (shiftDensity R c) (shiftDensity R c)| ≤
        A * (B:ℝ) * (R:ℝ)^4 * D := by
  rw [wShifted,wMeanBlock]
  simp only [wBox_eq hc.nonneg, ← sum_sub_distrib]
  have he : (A:ℝ)*B*(R:ℝ)^4*D = ∑ _a ∈ Icc 1 A, ∑ _b ∈ Icc 1 B, (R:ℝ)^4*D := by
    simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a ha => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun b hb => ?_
  exact double_transfer hc a b _ _ (fun m n => box (productWeight X H g) m (m+a) n (n+b))
    _ hD (h a b (mem_Icc.mp ha).2 (mem_Icc.mp hb).2)


end Erdos470.Elementary
end
