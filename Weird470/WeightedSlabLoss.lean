module

public import Weird470.WeightedSlab

/-!
# Error of the integer slab approximation with shift weights

Here a pointwise upper bound is affordable, since all endpoint and
rounding errors have power savings.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction.Lattice

variable {X H M A B m a b u : ℕ} {F L Q : ℝ} {g α β : ℕ → ℝ}

def wMeanBlock (X H M A B : ℕ) (g α β : ℕ → ℝ) :=
  ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, α a * β b *
    ∑ m ∈ Ico M (2*M), meanRow X H g a b m

private lemma slab_first_move (hM : 1 ≤ M) (hm : M ≤ m)
    (ha : a ≤ A) (hu : u ∈ slab (a*X) m) :
    |(↑(a*X/m):ℝ)-u| ≤ A*(X:ℝ)/(M:ℝ)^2 := by
  have hm₀ := hM.trans hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm₀
  have hm₁ : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hhi := (mem_Ioc.mp hu).2
  have hlo := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (mem_Ioc.mp hu).1
  have hu' : (a:ℝ)*X/(m+1) ≤ u := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)]
    exact_mod_cast hlo.le
  have hdiv : (↑(a*X/m):ℝ) ≤ a*(X:ℝ)/m := by
    rw [← Nat.cast_mul]
    exact Nat.cast_div_le
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hhi))]
  apply (sub_le_sub hdiv hu').trans
  rw [show (a:ℝ)*X/m - a*X/(m+1) = a*X/(m*(m+1)) by field_simp; ring, sq]
  gcongr
  linarith

private lemma slab_second_move (hb : b ≤ B) (hM : 0 < m)
    (hu : u ∈ slab (a*X) m) :
    |(↑(b*m):ℝ) - ↑(a*b*X/u)| ≤ B := by
  have hu₀ := slab_pos hu
  have he := (mem_slab hM hu₀).mp hu
  have hlo : b*m ≤ a*b*X/u := by
    rw [Nat.le_div_iff_mul_le hu₀, Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left b (show m*u ≤ a*X by
      rw [← he]; exact Nat.div_mul_le_self _ _))
    exact le_of_eq (by ring)
  have hhi : a*b*X/u ≤ b*(m+1) := by
    have hl := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (mem_Ioc.mp hu).1
    apply Nat.le_of_mul_le_mul_right _ hu₀
    calc
      _ ≤ a*b*X := Nat.div_mul_le_self _ _
      _ = b*(a*X) := by ring
      _ ≤ b*(u*(m+1)) := Nat.mul_le_mul_left _ hl.le
      _ = _ := by ring
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlo)),
    ← Nat.cast_sub hlo, Nat.cast_le]
  rw [Nat.mul_add, Nat.mul_one] at hhi
  omega



private def slabRow (X H : ℕ) (g : ℕ → ℝ) (a b m : ℕ) :=
  ∑ u ∈ slab (a*X) m, (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u)

private lemma weighted_error {s : Finset ℕ} {G : ℕ → ℝ} {x y D C W : ℝ}
    (h₁ : |(m:ℝ)⁻¹ - ∑ u ∈ s, (u:ℝ)⁻¹| ≤ x)
    (h₂ : (∑ u ∈ s, (u:ℝ)⁻¹) ≤ y)
    (hC : |C| ≤ D) (hW : 0 ≤ W) (hG : ∀ u ∈ s, |C-G u| ≤ W) :
    |(m:ℝ)⁻¹*C - ∑ u ∈ s, (u:ℝ)⁻¹ * G u| ≤ x * D + y * W := by
  have h := (abs_nonneg _).trans h₁
  apply (abs_sub_le _ ((∑ u ∈ s, (u:ℝ)⁻¹)*C) _).trans
  apply add_le_add
  · rw [← sub_mul, abs_mul]
    exact mul_le_mul h₁ hC (abs_nonneg _) h
  · rw [sum_mul, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h₂ hW)
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hG u hu) (by positivity)

private lemma slab_pair_loss (h : Window X H g F L) (hM : 1 ≤ M)
    (hs : M^2 ≤ 2*X) (ha : a ∈ Icc 1 A) (hb : b ∈ Icc 1 B) :
    |∑ m ∈ Ico M (2*M), (meanRow X H g a b m - slabRow X H g a b m)| ≤
    (2*(H:ℝ)+1) * (6 * variation F L * (A*(X:ℝ)/(M:ℝ)^2+B) + F^4/M) +
    ((2*(H:ℝ)+1) * F^4 * (2*(M:ℝ)^2/X)) * (a:ℝ)⁻¹ := by
  have hmp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hxp : 0 < (X:ℝ) := by exact_mod_cast h.Xpos
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  have hp : 0 < a*X := Nat.mul_pos ha₁ h.Xpos
  have hs' := hs.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left X ha₁))
  have hv := h.var_nonneg
  let W := (2*(H:ℝ)+1) * (variation F L * (A*(X:ℝ)/(M:ℝ)^2+B))
  have hw : 0 ≤ W := by unfold W; positivity
  have he (m : ℕ) (hm : m ∈ Ico M (2*M)) :
      |meanRow X H g a b m - slabRow X H g a b m| ≤
      (1/(M:ℝ)^2 + 2*M/((a*X:ℕ):ℝ)) * ((2*(H:ℝ)+1)*F^4) + 6/M * W := by
    apply weighted_error (slab_mass_error hM hm hp) (slab_mass_le hM hm hp hs')
      (h.corr_bound _ _) hw
    intro u hu
    exact h.corr_move (add_le_add (slab_first_move hM (mem_Ico.mp hm).1 ha₂ hu)
      (slab_second_move (mem_Icc.mp hb).2 (hM.trans (mem_Ico.mp hm).1) hu))
  apply (abs_sum_card he).trans_eq
  rw [Nat.card_Ico, show 2*M-M=M by omega, Nat.cast_mul]
  unfold W
  have hap : 0 < (a:ℝ) := by exact_mod_cast ha₁
  field_simp
  ring



theorem wMean_sub_slab (h : Window X H g F L) (hM : 1 ≤ M)
    (hs : M^2 ≤ 2*X) (hA : A ≤ X) (B : ℕ)
    (ha : ∀ a, |α a| ≤ Q) (hb : ∀ b, |β b| ≤ Q) :
    |wMeanBlock X H M A B g α β - wSlabSum X H M A B g α β| ≤
      Q^2 * slabLoss X H M A B F L := by
  let C := (2*(H:ℝ)+1) * (6 * variation F L * (A*(X:ℝ)/(M:ℝ)^2+B) + F^4/M)
  let D := (2*(H:ℝ)+1) * F^4 * (2*(M:ℝ)^2/X)
  have hD : 0 ≤ D := by unfold D; positivity
  have hslab : wSlabSum X H M A B g α β =
      ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, α a * β b *
        ∑ m ∈ Ico M (2*M), slabRow X H g a b m :=
    wSlab_reindex h hM A B
  rw [wMeanBlock,hslab]
  simp only [← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ∑ a ∈ Icc 1 A, ∑ _b ∈ Icc 1 B, (C + D * (a:ℝ)⁻¹) ≤
      slabLoss X H M A B F L := by
    calc
    _ = (A:ℝ)*B*C + B*D * ∑ a ∈ Icc 1 A, (a:ℝ)⁻¹ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
        mul_add, sum_add_distrib, ← mul_sum]
      ring
    _ ≤ (A:ℝ)*B*C + B*D * logScale X :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (sum_reciprocals (by omega))
        (by positivity))
    _ = _ := by unfold C D slabLoss; ring
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  conv_rhs => simp only [mul_sum]
  refine sum_le_sum fun a ha' => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun b hb' => ?_
  rw [abs_mul,abs_mul]
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (ha a)
  have hQ' : |α a| * |β b| ≤ Q^2 := by
    rw [sq]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) hQ
  exact mul_le_mul hQ' (slab_pair_loss h hM hs ha' hb') (abs_nonneg _) (sq_nonneg _)


end Erdos470.Elementary
end
