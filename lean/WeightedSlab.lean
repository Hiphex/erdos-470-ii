import WeightedHyperbola

/-!
# Transferring the weighted Fourier bound to integer slabs

Only the exact signed rational quadratic slopes and frequencies in
the stated band are used.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice PrimeReduction.Cyclic

variable {N : ℕ} [NeZero N] {X H M A B T : ℕ}
    {g α β : ℕ → ℝ} {F L E D W ρ δ : ℝ}

theorem RationalWaves.central {p : Parameters} (hw : RationalWaves X H T g)
    (h : Window X H g F L) (hN : 2*H < N)
    (hq : p.denom ≤ T) (hp : p.num ≤ T)
    (hf : p.chirpFreq/N ≤ T*(H:ℝ)/X) (he : (H:ℝ)/T ≤ N * E) :
    CentralBound p X (pad N X H g) E := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  intro r hr k hk
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hr
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hq₁
  have hnum : (-r.2).natAbs ≤ T := by
    rw [offsets,mem_Icc] at hq₂
    omega
  have hα : slope X r / 2 = ((-r.2:ℤ):ℝ)/(2*r.1*(X:ℝ)) := by
    rw [PrimeReduction.Cyclic.slope,Int.cast_neg,div_div]
    ring
  have hβ : |-(k.valMinAbs:ℝ)/N| ≤ T*(H:ℝ)/X := by
    rw [abs_div, abs_neg, abs_of_pos hn]
    exact (div_le_div_of_nonneg_right (PrimeReduction.Cyclic.mem_band.mp hk) hn.le).trans hf
  rw [h.hat_pad hN,hα,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left
    ((hw _ hlo (hhi.trans hq) _ hnum _ hβ).trans he) (inv_nonneg.mpr hn.le)).trans_eq
  exact inv_mul_cancel_left₀ hn.ne' _

def wSlabSum (X H M A B : ℕ) (g α β : ℕ → ℝ) :=
  ∑ u ∈ Icc 1 (2*H), (u:ℝ)⁻¹ * ∑ a ∈ slabRows X M A u, ∑ b ∈ Icc 1 B,
    α a * β b * plainCorr X H g u (a*b*X/u)

theorem wSlab_eq (h : Window X H g F L) (hN : 4*H + 2*M*B + 1 < N) (A : ℕ) :
    (wSlabSum X H M A B g α β:ℂ) =
      N * wHyperbola α β X (pad N X H g) (gridRows N H)
        (fun u => slabRows X M A u.val) B := by
  rw [wSlabSum, Complex.ofReal_sum, wHyperbola, mul_sum]
  apply sum_bij' (fun (u : ℕ) _ => (u:ZMod N)) (fun r _ => r.val)
  · intro u hu
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
    rw [mem_gridRows, ZMod.val_natCast_of_lt (by omega)]
    exact ⟨hlo,hhi⟩
  · exact fun r hr => mem_Icc.mpr (mem_gridRows.mp hr)
  · intro u hu
    exact ZMod.val_natCast_of_lt (by have := mem_Icc.mp hu; omega)
  · exact fun r _ => ZMod.natCast_zmod_val r
  · intro u hu
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
    have he : (u:ZMod N).val = u := ZMod.val_natCast_of_lt (by omega)
    simp only [he, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, vShift_int]
    rw [mul_left_comm]
    congr 1
    simp only [mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hv := slab_shift_le hlo ha hb
    rw [h.corr_pad (N := N) (by omega)]
    ring

/-- An explicit ordinary-integer bound in terms of the quadratic-wave input. -/
theorem wSlab_bound (h : Window X H g F L) (hN : 4*H + 2*M*B + 1 < N)
    {p : Parameters} {U : Finset (ZMod N)}
    (hU : U ⊆ gridRows N H) (had : Admissible p X A B U F L E)
    (hρ : 0 ≤ ρ)
    (hsize : ∀ u ∈ U, rowSize α β (slabRows X M A u.val) B u.val ≤ ρ)
    (hdiscard : ∑ u ∈ gridRows N H \ U,
      rowSize α β (slabRows X M A u.val) B u.val ≤ δ)
    (hW : 1 ≤ W) (ha : ShiftWeight A W α) (hb : ShiftWeight B W β)
    (hD : 1 ≤ D) (he : p.T = D^2)
    (hp : CentralBound p X (pad N X H g) E) :
    |wSlabSum X H M A B g α β| ≤ N * wHyperLoss p U A B D W δ ρ F L E := by
  have hx : 0 < X := by have := h.sep; omega
  have hn : 2*H+1 < N := by omega
  have hwrap : NoWrap (pad N X H g) U := by
    intro u hu t ht
    have := h.pad_support t ht
    have := mem_gridRows.mp (hU hu)
    omega
  rw [← Real.norm_eq_abs, ← Complex.norm_real, wSlab_eq h hN A, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  exact wHyperbola_bound (by exact_mod_cast hx) had h.nonneg h.pad_size (h.pad_diff hn)
    (fun t ht => by have := h.pad_support t ht; omega) hwrap hU
    (fun _ hu => (mem_gridRows.mp hu).1) (fun _ _ => filter_subset _ _)
    hρ hsize hdiscard hW ha hb hD he hp



theorem wSlab_reindex (h : Window X H g F L) (hM : 1 ≤ M) (A B : ℕ) :
    wSlabSum X H M A B g α β =
    ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, α a * β b * ∑ m ∈ Ico M (2*M), ∑ u ∈ slab (a*X) m,
      (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u) := by
  rw [wSlabSum]
  conv_lhs => simp only [slabRows, sum_filter, mul_ite, mul_zero, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have he (b : ℕ) : (∑ m ∈ Ico M (2*M), ∑ u ∈ slab (a*X) m,
      (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u)) =
      ∑ u ∈ Icc 1 (2*H) with M*u ≤ a*X ∧ a*X < 2*M*u,
      (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u) := by
    exact sum_slabs hM _ _ _ (fun _ hu => by rw [h.corr_large hu, mul_zero])
  simp_rw [he, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := Icc 1 B)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_ite_irrel]
  simp [mul_left_comm]

#print axioms RationalWaves.central
#print axioms wSlab_bound
#print axioms wSlab_reindex

end Erdos470.Elementary
end
