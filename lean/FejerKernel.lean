import CellResidues

/-!
# Finite Fejér kernels on the lattice cells

A pointwise error bound for first-difference controlled functions on a
cyclic group. The kernel here has total mass N K before normalization.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {N : ℕ} [NeZero N] {X K : ℕ} {P : ZMod N → ℂ} {V : ℝ}

def fejerK (K : ℕ) (r : ZMod N) : ℂ :=
  ∑ h ∈ range K, ∑ l ∈ range K, ZMod.stdAddChar (((h:ZMod N)-(l:ZMod N))*r)

theorem fejer_mass (hK : K ≤ N) :
    ∑ r : ZMod N, fejerK K r = (N:ℂ)*K := by
  have hz {h l : ℕ} (hh : h < K) (hl : l < K) (hne : h ≠ l) :
      (∑ r : ZMod N, ZMod.stdAddChar (((h:ZMod N)-(l:ZMod N))*r)) = 0 := by
    have hne' : (h:ZMod N) - (l:ZMod N) ≠ 0 := by
      intro he
      have he' := congrArg ZMod.val (sub_eq_zero.mp he)
      rw [ZMod.val_natCast_of_lt (hh.trans_le hK), ZMod.val_natCast_of_lt (hl.trans_le hK)] at he'
      exact hne he'
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hne')
  rw [show (N:ℂ)*K = ∑ _ ∈ range K, (N:ℂ) by simp [mul_comm]]
  unfold fejerK
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm, sum_eq_single_of_mem h hh (fun l hl hne =>
    hz (mem_range.mp hh) (mem_range.mp hl) (Ne.symm hne))]
  simp [AddChar.map_zero_eq_one]

theorem fejer_norm (K : ℕ) (r : ZMod N) :
    ‖fejerK K r‖ = ‖∑ h ∈ range K, ZMod.stdAddChar r ^ h‖ ^ 2 := by
  have he : fejerK K r = (∑ h ∈ range K, ZMod.stdAddChar r ^ h) *
      conj (∑ l ∈ range K, ZMod.stdAddChar r ^ l) := by
    unfold fejerK
    rw [sum_comm]
    simp only [map_sum, sum_mul, mul_sum, ← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul, conj_stdAddChar, ← AddChar.map_add_eq_mul, sub_mul, ← sub_eq_add_neg]
  rw [he, norm_mul, Complex.norm_conj, sq]

theorem fejer_decay (K : ℕ) (r : ZMod N) :
    ‖fejerK K r‖ * |(r.valMinAbs:ℝ)| ≤
      ((N:ℝ)^2/4) * |(r.valMinAbs:ℝ)|⁻¹ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha := abs_nonneg (r.valMinAbs:ℝ)
  rcases ha.eq_or_lt with h0|h0
  · simp [← h0]
  have hb := mul_le_mul_of_nonneg_left (chord_centered r)
    (norm_nonneg (∑ h ∈ range K, ZMod.stdAddChar r ^ h))
  rw [← norm_mul, geom_sum_mul] at hb
  have hd := hb.trans (norm_sub_le _ _)
  rw [norm_pow, norm_stdAddChar, one_pow, norm_one, ← mul_div_assoc, div_le_iff₀ hn] at hd
  have he : ‖∑ h ∈ range K, ZMod.stdAddChar r ^ h‖ * |(r.valMinAbs:ℝ)| ≤ (N:ℝ)/2 := by
    linarith
  rw [fejer_norm, ← div_eq_mul_inv, le_div_iff₀ h0, mul_assoc, ← sq, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by ring)

theorem sum_injective_nat {ι : Type} {s : Finset ι} {t : Finset ℕ} {f : ℕ → ℝ}
    (φ : ι → ℕ) (hφ : ∀ r ∈ s, φ r ∈ t) (hi : Set.InjOn φ s)
    (hf : ∀ j ∈ t, 0 ≤ f j) : ∑ r ∈ s, f (φ r) ≤ ∑ j ∈ t, f j := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hφ) (fun j hj _ => hf j hj)

omit [NeZero N] in
private lemma center_cast (r : ZMod N) :
    (r.valMinAbs.natAbs:ℝ) = |(r.valMinAbs:ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma center_side {s : Finset (ZMod N)} (hn : N ≤ 2*X+2)
    (hs : ∀ r ∈ s, ∀ u ∈ s, r.valMinAbs.natAbs = u.valMinAbs.natAbs → r.valMinAbs = u.valMinAbs) :
    ∑ r ∈ s, |(r.valMinAbs:ℝ)|⁻¹ ≤ logScale X := by
  let φ (r : ZMod N) := r.valMinAbs.natAbs
  have hi : Set.InjOn φ s := fun r hr u hu h => ZMod.valMinAbs_inj.mp (hs r hr u hu h)
  have hφ (r : ZMod N) (_ : r ∈ s) : φ r ∈ insert 0 (Icc 1 N) := by
    unfold φ
    have := r.natAbs_valMinAbs_le
    rw [mem_insert, mem_Icc]
    omega
  have he := sum_injective_nat (f := fun j => (j:ℝ)⁻¹) φ hφ hi (fun j _ => by positivity)
  simp only [φ, center_cast, sum_insert (show 0 ∉ Icc 1 N by simp), Nat.cast_zero,
    inv_zero, zero_add] at he
  exact he.trans (sum_reciprocals hn)

theorem center_harmonic (hn : N ≤ 2*X+2) :
    ∑ r : ZMod N, |(r.valMinAbs:ℝ)|⁻¹ ≤ 2*logScale X := by
  rw [← sum_filter_add_sum_filter_not univ (fun r : ZMod N => 0 ≤ r.valMinAbs), two_mul]
  apply add_le_add <;> apply center_side hn <;> intro r hr u hu he <;>
    simp only [mem_filter] at hr hu <;> omega



omit [NeZero N] in
private lemma cyclic_step (hd : ∀ t, ‖diff P t‖ ≤ V) (x : ZMod N) (j : ℕ) :
    ‖P (x+(j:ZMod N)) - P x‖ ≤ (j:ℝ)*V := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm (_*V)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P (x+(j:ZMod N))) _).trans
      (add_le_add (hd _) ih)

omit [NeZero N] in
theorem cyclic_move (hd : ∀ t, ‖diff P t‖ ≤ V) (x r : ZMod N) :
    ‖P (x-r) - P x‖ ≤ |(r.valMinAbs:ℝ)| * V := by
  rw [← center_cast]
  rcases Int.natAbs_eq r.valMinAbs with he|he
  · have h : r = (r.valMinAbs.natAbs:ZMod N) := by
      simpa only [ZMod.coe_valMinAbs, Int.cast_natCast] using congrArg (Int.cast (R := ZMod N)) he
    rw [norm_sub_rev]
    simpa only [← h, sub_add_cancel] using cyclic_step hd (x-r) r.valMinAbs.natAbs
  · have h : r = -(r.valMinAbs.natAbs:ZMod N) := by
      simpa only [ZMod.coe_valMinAbs, Int.cast_natCast, Int.cast_neg] using
        congrArg (Int.cast (R := ZMod N)) he
    rw [sub_eq_add_neg x r, show -r = (r.valMinAbs.natAbs:ZMod N) by rw [neg_eq_iff_eq_neg]; exact h]
    exact cyclic_step hd x _

def fejerPoly (K : ℕ) (P : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (K:ℂ)⁻¹ * ∑ h ∈ range K, ∑ l ∈ range K,
    ZMod.stdAddChar (((h:ZMod N)-(l:ZMod N))*x) * hat P ((h:ZMod N)-(l:ZMod N))

private lemma translate_hat (k x : ZMod N) :
    ∑ r : ZMod N, ZMod.stdAddChar (k*r)*P (x-r) =
      (N:ℂ)*(ZMod.stdAddChar (k*x)*hat P k) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [hat_apply, mul_left_comm (N:ℂ), mul_inv_cancel_left₀ hn, mul_sum]
  apply Fintype.sum_equiv (Equiv.subLeft x)
  intro r
  change _ = ZMod.stdAddChar (k*x) * (ZMod.stdAddChar (-((x-r)*k)) * P (x-r))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, show k*x + -((x-r)*k) = k*r by ring]

theorem fejer_error_eq (hK : 1 ≤ K) (hKN : K ≤ N) (x : ZMod N) :
    ∑ r : ZMod N, fejerK K r * (P (x-r) - P x) =
      (N:ℂ)*K * (fejerPoly K P x - P x) := by
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, fejer_mass hKN]
  congr 1
  rw [fejerPoly, mul_assoc, mul_inv_cancel_left₀ hk]
  simp only [fejerK, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun l _ => translate_hat _ _

theorem fejer_error (hK : 1 ≤ K) (hKN : K ≤ N) (hn : N ≤ 2*X+2)
    (hd : ∀ t, ‖diff P t‖ ≤ V) (x : ZMod N) :
    ‖P x - fejerPoly K P x‖ ≤ N * V * logScale X / K := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hd 0)
  have hp := logScale_pos X
  have hn' : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  rw [norm_sub_rev]
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)*K by positivity)
  calc
    _ = ‖∑ r : ZMod N, fejerK K r * (P (x-r) - P x)‖ := by
      rw [fejer_error_eq hK hKN, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    _ ≤ ∑ r : ZMod N, ‖fejerK K r * (P (x-r) - P x)‖ := norm_sum_le _ _
    _ ≤ ∑ r : ZMod N, ((N:ℝ)^2/4)*|(r.valMinAbs:ℝ)|⁻¹*V := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (cyclic_move hd x r) (norm_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (fejer_decay K r) hV)
    _ ≤ ((N:ℝ)^2/4)*(2*logScale X)*V := by
      rw [← sum_mul, ← mul_sum]
      gcongr
      exact center_harmonic hn
    _ ≤ _ := by
      field_simp
      nlinarith [show (0:ℝ) ≤ N^2 * V * logScale X by positivity]

#print axioms fejer_mass
#print axioms center_harmonic
#print axioms fejer_error

end PrimeReduction.Lattice
end
