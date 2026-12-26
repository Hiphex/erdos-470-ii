module

public import Weird470.ResidueCells

/-!
# Summing complete and partial cells

A single bound applies to all pairs of moduli up to R². The grid
length, progression length and Fourier degree are global for the block.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Lattice

variable {X H M A B R ℓ K : ℕ} {g : ℕ → ℝ} {F L : ℝ}

private lemma blocks_eq (f : ℕ → ℝ) (M ℓ C : ℕ) :
    (∑ m ∈ Ico M (cellStart M ℓ C), f m) =
      ∑ c ∈ range C, ∑ t ∈ range ℓ, f (cellStart M ℓ c + t) := by
  induction C with
  | zero => simp [cellStart]
  | succ C ih =>
    have he : cellStart M ℓ (C+1) = cellStart M ℓ C + ℓ := by
      simp [cellStart, Nat.add_mul, Nat.add_assoc]
    rw [sum_range_succ, ← ih, he, ← sum_Ico_consecutive f
      (show M ≤ cellStart M ℓ C from Nat.le_add_right _ _) (Nat.le_add_right _ _),
      sum_Ico_eq_sum_range f (cellStart M ℓ C), Nat.add_sub_cancel_left]

private lemma blocks_bound {f R : ℕ → ℝ} {T S : ℝ} (hℓ : 1 ≤ ℓ) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hpartial : ∀ m, M ≤ m → |f m| ≤ T)
    (hfull : ∀ c ∈ range (M/ℓ),
      |∑ t ∈ range ℓ, f (cellStart M ℓ c+t)| ≤ ℓ*S + R c) :
    |∑ m ∈ Ico M (2*M), f m| ≤ ℓ*T + M*S + ∑ c ∈ range (M/ℓ), R c := by
  let n := cellStart M ℓ (M/ℓ)
  have hn : M ≤ n := Nat.le_add_right _ _
  have hm : n ≤ 2*M := by
    unfold n cellStart
    have := Nat.div_mul_le_self M ℓ
    omega
  have he : 2*M - n ≤ ℓ := by
    unfold n cellStart
    have := Nat.lt_div_mul_add (a := M) hℓ
    omega
  have ht : |∑ m ∈ Ico n (2*M), f m| ≤ ℓ*T := by
    apply (abs_sum_card (s := Ico n (2*M))
      (fun m hm => hpartial m (hn.trans (mem_Ico.mp hm).1))).trans
    rw [Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hT
  rw [← sum_Ico_consecutive f hn hm, add_comm (∑ _ ∈ Ico M n, _), add_assoc]
  apply (abs_add_le _ _).trans
  refine add_le_add ht ?_
  unfold n
  rw [blocks_eq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hfull).trans
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self M ℓ) hS)
    (le_refl _)

structure ResReady (X H M B R ℓ K : ℕ) : Prop where
  positive : 1 ≤ M
  short : M ≤ X
  square : M^2 ≤ 2*X
  period : M*R^2 ≤ X
  shift : 2*H/M ≤ B
  length : 1 ≤ ℓ
  width : 2*(R^2*ℓ) ≤ M
  modes : 1 ≤ K
  degree : 2*K ≤ M
  rounding : K*R^2*ℓ ≤ M
  step : K*R^2*X*ℓ^2 ≤ M^3

def resCellLoss (X H M A B R ℓ K : ℕ) (F L : ℝ) :=
  (R:ℝ)^2*ℓ*partialCost H M B F + M*resRowCost X H M A B (R^2*ℓ) F L +
  4*(M:ℝ)*R^2*((B:ℝ)+1)*variation F L *
    (M*logScale X * (1/(K:ℝ) + 10000*(R:ℝ)^2*logScale X/ℓ))

theorem resCellLoss_nonneg (h : Window X H g F L) (M A B R ℓ K : ℕ) :
    0 ≤ resCellLoss X H M A B R ℓ K F L := by
  have := h.var_nonneg
  have := logScale_pos X
  unfold resCellLoss partialCost resRowCost drift
  positivity

theorem row_approx (h : Window X H g F L) (hX : 2*H ≤ X) (r : ResReady X H M B R ℓ K)
    (A : ℕ) : RowApprox X H M A B R g (resCellLoss X H M A B R ℓ K F L) := by
  intro a b ha hb u v i j hu hu' hv hv'
  have hw : 2*ℓ ≤ M := by
    exact (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (hu.trans hu'))).trans r.width
  have hD := resProgressionLoss_sum r.positive r.short r.square r.length hu hv hu' hv' hw
    r.degree r.rounding r.step
  let Z := 4*(M:ℝ)*R^2*((B:ℝ)+1)*variation F L
  have hV := h.var_nonneg
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hT : 0 ≤ partialCost H M B F := by unfold partialCost; positivity
  have hS : 0 ≤ resRowCost X H M A B (R^2*ℓ) F L := by unfold resRowCost drift; positivity
  rw [← resDifference_sum, resCellLoss]
  apply le_trans (blocks_bound (R := fun c => Z * resProgressionLoss X ℓ K u v
    (cellStart M (u*ℓ) c)) (Nat.mul_pos hu r.length) hT hS
    (fun m hm => res_partial h r.positive hm hu hv r.shift a b i j) ?_)
  · rw [← mul_sum]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul_right ℓ hu') hT) (le_refl _))
      (mul_le_mul_of_nonneg_left hD hZ)
  · intro c hc
    obtain ⟨hm,hm'⟩ := cellStart_bounds hc
    exact res_full h hX r.positive hm (by omega) hu hv hu' hv' r.period r.shift
      r.width r.modes r.degree ha hb i j


end Erdos470.Elementary
end
