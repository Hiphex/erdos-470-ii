import WeightedSlabLoss

/-!
# Uniform row bounds without a logarithm in the ambient scale

Small rows are summed using an inverse square root. The cutoff ensures
that the remaining reciprocal mass is bounded solely in terms of d.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B : ℕ} {d P : ℝ} {α β : ℕ → ℝ}

theorem sum_sqrt_inv (n : ℕ) :
    ∑ i ∈ Icc 1 n, (Real.sqrt (i:ℝ))⁻¹ ≤ 2 * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  let G (i : ℕ) := 2 * Real.sqrt (↑(i-1):ℝ)
  have he : ∑ i ∈ Icc 1 n, (G (i+1)-G i) = 2 * Real.sqrt n := by
    rw [sum_Icc_sub hn]
    simp [G]
  rw [← he]
  refine sum_le_sum fun i hi => ?_
  have hi' := (mem_Icc.mp hi).1
  have his : 0 < (i:ℝ) := by exact_mod_cast hi'
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr his)]
  simp only [G,Nat.add_sub_cancel]
  have hei : (↑(i-1):ℝ) = (i:ℝ)-1 := by rw [Nat.cast_sub hi',Nat.cast_one]
  nlinarith only [sq_nonneg (Real.sqrt (i:ℝ)-Real.sqrt (↑(i-1):ℝ)),
    Real.sq_sqrt his.le, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (i-1)),hei]

theorem wide_reciprocal (hH : 0 < (H:ℝ)) (hd : 0 < d) :
    ∑ u ∈ wideRows N H (d^2), (u.val:ℝ)⁻¹ ≤ 2*d^2 := by
  apply (sum_le_card_nsmul _ _ ((H:ℝ)/d^2)⁻¹ fun u hu =>
    inv_anti₀ (by positivity) (mem_filter.mp hu).2).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right wideRows_card (by positivity : 0 ≤ ((H:ℝ)/d^2)⁻¹)).trans_eq
  field_simp

theorem wide_size (hH : 0 < (H:ℝ)) (hd : 0 < d) (hp : 1 ≤ P)
    (ha : ShiftWeight A P α) (hb : ShiftWeight B P β)
    {u : ZMod N} (hu : u ∈ wideRows N H (d^2)) (X M : ℕ) :
    rowSize α β (slabRows X M A u.val) B u.val ≤
      ((H:ℝ)/d^2)⁻¹ * ((P*A)*(P*B)) := by
  have hp' := zero_lt_one.trans_le hp
  unfold rowSize
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact inv_anti₀ (by positivity) (mem_filter.mp hu).2
  · exact mul_le_mul (ha.total hp (filter_subset _ _)) (hb.total hp (Subset.rfl))
      (by positivity) (by positivity)

private lemma discard_row (hX : 0 < X) (hp : 1 ≤ P)
    (ha : ShiftWeight A P α) (hb : ShiftWeight B P β) {u : ℕ} (hu : 1 ≤ u) (M : ℕ) :
    rowSize α β (slabRows X M A u) B u ≤
      Real.sqrt (2*M/(X:ℝ) * (P*A)) * (P*B) * (Real.sqrt (u:ℝ))⁻¹ := by
  have hut : 0 < (u:ℝ) := by exact_mod_cast hu
  have hpu := Real.sqrt_pos.mpr hut
  have hp' := zero_lt_one.trans_le hp
  have he : ∑ i ∈ slabRows X M A u, |α i| ≤
      Real.sqrt (2*M/(X:ℝ) * (P*A)) * Real.sqrt (u:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hut.le]
    apply (ha.local_sq (filter_subset _ _)).trans
    exact (mul_le_mul_of_nonneg_right (slabRows_size hX M A u) (by positivity)).trans_eq (by ring)
  unfold rowSize
  apply (mul_le_mul_of_nonneg_left (mul_le_mul he (hb.total hp Subset.rfl)
    (by positivity) (by positivity)) (by positivity : 0 ≤ (u:ℝ)⁻¹)).trans_eq
  field_simp
  rw [Real.sq_sqrt hut.le]
  ring

theorem discard_size (hX : 0 < X) (hd : 0 < d) (hp : 1 ≤ P)
    (ha : ShiftWeight A P α) (hb : ShiftWeight B P β) (M H : ℕ) :
    ∑ u ∈ gridRows N H \ wideRows N H (d^2),
      rowSize α β (slabRows X M A u.val) B u.val ≤
      Real.sqrt (2*M/(X:ℝ)*(P*A)) * (P*B) * (2 * Real.sqrt ((H:ℝ)/d^2)) := by
  have hp' := zero_lt_one.trans_le hp
  apply le_trans (sum_le_sum fun u hu =>
    discard_row hX hp ha hb (mem_gridRows.mp (mem_sdiff.mp hu).1).1 M)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_injective_nat (f := fun i => (Real.sqrt (i:ℝ))⁻¹) ZMod.val
    (t := Icc 1 ⌊(H:ℝ)/d^2⌋₊) ?_ (ZMod.val_injective N).injOn (fun _ _ => by positivity)).trans
  · apply (sum_sqrt_inv _).trans
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le (by positivity))) (by positivity)
  · intro u hu
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hu
    have he : (u.val:ℝ) ≤ H/d^2 := le_of_not_ge fun h => hn (mem_filter.mpr ⟨hg,h⟩)
    exact mem_Icc.mpr ⟨(mem_gridRows.mp hg).1,Nat.le_floor he⟩

#print axioms wide_reciprocal
#print axioms wide_size
#print axioms discard_size

end Erdos470.Elementary
end
