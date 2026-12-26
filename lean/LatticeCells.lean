import CellSpacing

/-!
# Assembling the lattice cells

A terminal incomplete cell is counted directly. Full cells use the
frozen arithmetic progression and the summed error for its mean.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {X H M A B ℓ K m a b : ℕ} {F L : ℝ} {g : ℕ → ℝ}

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

private lemma Window.frozen_mean (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hMX : M ≤ X) (hm : M ≤ m) (hm' : m ≤ 2*M)
    (hB : 2*H/M ≤ B) (hw : 2*ℓ ≤ M) (hK : 1 ≤ K) (hb : 2*K ≤ M)
    (a b : ℕ) :
    |∑ t ∈ range ℓ, (frozenRow X H g a b m t - cellMean X H g a b m)| ≤
      4*(M:ℝ)*((B:ℝ)+1)*variation F L * progressionLoss X ℓ K m := by
  have : NeZero m := ⟨by omega⟩
  have he := progression_mean hK (hb.trans hm) (by omega : m ≤ 2*X+2)
    (h.periodic_diff hM hm hB a b) ℓ (X/m)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  have hr (t : ℕ) (ht : t ∈ range ℓ) :
      (↑(frozenRow X H g a b m t - cellMean X H g a b m):ℂ) =
      periodic X H g a b m ((t:ZMod m)*((X/m:ℕ):ZMod m)) - hat (periodic X H g a b m) 0 := by
    rw [Complex.ofReal_sub, h.periodic_row hX hM hm hw (mem_range.mp ht), periodic_mean]
  rw [sum_congr rfl hr]
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (progressionLoss_nonneg _ _ _ _)
  have := h.var_nonneg
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm' : (m:ℝ) ≤ 2*M)
    (by positivity : 0 ≤ 2*((B:ℝ)+1)*variation F L)).trans_eq (by ring)

private def rowCost (X H M A B ℓ : ℕ) (F L : ℝ) :=
  2*((B:ℝ)+1)*variation F L*drift X M A B ℓ +
  (2*(H:ℝ)+1)*(variation F L*drift X M A B ℓ/M + F^4*ℓ/(M:ℝ)^2)

private lemma Window.full_cell (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hMX : M ≤ X) (hm : M ≤ m) (hm' : m ≤ 2*M)
    (hB : 2*H/M ≤ B) (hw : 2*ℓ ≤ M) (hK : 1 ≤ K) (hk : 2*K ≤ M)
    (ha : a ≤ A) (hb : b ≤ B) :
    |∑ t ∈ range ℓ, (actualRow X H g a b (m+t) - meanRow X H g a b (m+t))| ≤
      ℓ*rowCost X H M A B ℓ F L +
      4*(M:ℝ)*((B:ℝ)+1)*variation F L * progressionLoss X ℓ K m := by
  let q (t : ℕ) := (actualRow X H g a b (m+t) - frozenRow X H g a b m t) +
    (cellMean X H g a b m - meanRow X H g a b (m+t))
  have hq (t : ℕ) (ht : t ∈ range ℓ) : |q t| ≤ rowCost X H M A B ℓ F L :=
    (abs_add_le _ _).trans (add_le_add (h.freeze_error hM hm hB (mem_range.mp ht) ha hb)
      (h.thaw_error hM hm (mem_range.mp ht) ha hb))
  have he (t : ℕ) : actualRow X H g a b (m+t) - meanRow X H g a b (m+t) =
      q t + (frozenRow X H g a b m t - cellMean X H g a b m) := by unfold q; ring
  simp only [he, sum_add_distrib]
  apply (abs_add_le _ _).trans
  exact add_le_add (by simpa only [card_range] using abs_sum_card hq)
    (h.frozen_mean hX hM hMX hm hm' hB hw hK hk a b)



variable {N : ℕ} [NeZero N] {p : Parameters} {V : Finset (ZMod N)} {E : ℝ}

/-- Difference between the positive-shift sum and the corresponding sum
of means. Residue sampling and its variation error are included. -/
theorem Window.cell_bound (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hMX : M ≤ X) (hs : M^2 ≤ 2*X)
    (r : BlockReady p V X H M A B ℓ K F L E) :
    |shifted X H M A B g - meanBlock X H M A B g| ≤
      cellLoss X H M A B ℓ K F L := by
  let T := ((B:ℝ)+1)*F^4 + (2*(H:ℝ)+1)*F^4/M
  let S := rowCost X H M A B ℓ F L
  let R := 4*(M:ℝ)*((B:ℝ)+1)*variation F L
  let D := M*logScale X*((1:ℝ)/K + 10000*logScale X/ℓ)
  have hv := h.var_nonneg
  have hT : 0 ≤ T := by unfold T; positivity
  have hS : 0 ≤ S := by unfold S rowCost drift; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hD := progressionLoss_sum hM hMX hs r.cell r.cellWidth r.bandWidth
    r.slopeRound r.slopeStep
  have he (a b : ℕ) (ha : a ≤ A) (hb : b ≤ B) :
      |∑ m ∈ Ico M (2*M), (actualRow X H g a b m - meanRow X H g a b m)| ≤
        ℓ*T + M*S + R*D := by
    apply le_trans (blocks_bound (R := fun c => R * progressionLoss X ℓ K (cellStart M ℓ c))
      r.cell hT hS (fun m hm => h.partial_error hM hm r.shiftB a b) ?_)
    · rw [← mul_sum]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hD hR)
    intro c hc
    obtain ⟨hm,hm'⟩ := cellStart_bounds hc
    exact h.full_cell hX hM hMX hm (by omega) r.shiftB r.cellWidth r.modes r.bandWidth ha hb
  change |(∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M), actualRow X H g a b m)
    - meanBlock X H M A B g| ≤ _
  simp only [meanBlock, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Icc 1 A, ∑ _ ∈ Icc 1 B, (ℓ*T + M*S + R*D) := by
      refine sum_le_sum fun a ha => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun b hb => he a b (mem_Icc.mp ha).2 (mem_Icc.mp hb).2
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      unfold T S R D rowCost cellLoss
      ring

theorem Window.shift_bound (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hMX : M ≤ X) (hs : M^2 ≤ 2*X)
    (r : BlockReady p V X H M A B ℓ K F L E)
    (hw : ∀ α β : ℝ, |α| ≤ p.num/(2*(X:ℝ)) → |β| ≤ p.chirpFreq/N →
      ‖quadWave X H g α β‖ ≤ N * E) :
    10*(X:ℝ)*H * (4*shifted X H M A B g + shiftError M A B F) ≤
      blockCost p V X H M A B ℓ K F L E := by
  have h₁ := le_trans (le_abs_self _) (h.cell_bound hX hM hMX hs r)
  have h₂ := le_trans (le_abs_self _) (h.mean_sub_slab hM hs r.shortA B)
  have h₃ := le_trans (le_abs_self _) (h.slab_bound r.pad r.rows r.cuts hw)
  unfold blockCost
  gcongr
  linarith

/-- Unrestricted real bilinear cancellation from ordinary quadratic sums.
Each dyadic block may choose its own cell widths and shift ranges. -/
theorem Window.bilinear {U D : ℕ} {Z : ℝ}
    (h : Window X H g F L) (hX : 2*H ≤ X)
    (hD : X+H < 2^D*(U+1)) (hZ : 0 ≤ Z) (hsmall : (X+H).sqrt ≤ H)
    (p : Parameters) (V : Finset (ZMod N))
    (hw : ∀ α β : ℝ, |α| ≤ p.num/(2*(X:ℝ)) → |β| ≤ p.chirpFreq/N →
      ‖quadWave X H g α β‖ ≤ N * E)
    (hc : ∀ M, U < M → M ≤ (X+H).sqrt → ∃ A B ℓ K : ℕ,
      BlockReady p V X H M A B ℓ K F L E ∧ blockCost p V X H M A B ℓ K F L E ≤ Z^4) :
    BilinearBound X H U g (2 * D * Z) := by
  apply bilinear_of_shifts hD hZ hsmall h.sep h.nonneg (fun x _ => h.size x)
  intro M hM hs
  obtain ⟨A,B,ℓ,K,r,hc⟩ := hc M hM hs
  have hs' : M^2 ≤ 2*X := by rw [sq]; exact ((Nat.le_sqrt.mp hs).trans (by omega : X+H ≤ 2*X))
  exact ⟨A,B,r.shiftA,r.shiftB,(h.shift_bound hX (by omega) (by omega) hs' r hw).trans hc⟩

#print axioms Window.cell_bound
#print axioms Window.shift_bound
#print axioms Window.bilinear

end PrimeReduction.Lattice
end
